// SPDX-License-Identifier: MIT
//! The pool's operations written directly in Rust, to compare instruction counts
//! with. It uses the core's own layout and algorithm, is safe Rust and proves
//! nothing. Nothing but this test program may use it.

use cada_pool::Handle;

/// Where the parts are; see `Cada.Core.Pool`.
const NAME: usize = 4;
const TOP: usize = 5;
const MIDDLE: usize = 6;
const SLOTS: usize = 22;

/// The word that holds the last generation above 16 bits.
const LIMITS: usize = 3;

/// The word of a retired slot.
const RETIRED: u64 = 1 << 49;

/// The word of a closed slot, below twice its generation.
const CLOSED: u64 = 1 << 50;

/// A pool in the caller's memory, like `cada_pool::Pool`.
pub(crate) struct Direct<'a> {
    memory: &'a mut [u64],
    capacity: usize,
    batch: usize,
}

/// A bit of a word.
const fn bit(i: usize) -> u64 {
    1 << (i % 64)
}

/// The number of the lowest set bit of a word that is not 0.
const fn lowest(word: u64) -> usize {
    word.trailing_zeros() as usize
}

impl<'a> Direct<'a> {
    /// Starts a pool with every slot free, this name and the generations from `first` to
    /// `last`.
    pub(crate) fn start(
        memory: &'a mut [u64],
        capacity: usize,
        batch: usize,
        (first, last): (u64, u64),
        name: u64,
    ) -> Self {
        memory.fill(0);
        memory[LIMITS] = last << 16;
        memory[NAME] = name;
        let mut pool = Self {
            memory,
            capacity,
            batch,
        };
        for i in 0..capacity {
            pool.memory[SLOTS + i] = first * 2;
            pool.raise(i);
        }
        pool
    }

    /// Where the leaf words start.
    #[inline]
    fn leaves(&self) -> usize {
        SLOTS + self.capacity
    }

    /// Marks slot `i` free.
    #[inline]
    fn raise(&mut self, i: usize) {
        let leaf = self.leaves() + i / 64;
        let old = self.memory[leaf];
        self.memory[leaf] = old | bit(i);
        if old == 0 {
            let old = self.memory[MIDDLE + i / 4096];
            self.memory[MIDDLE + i / 4096] = old | bit(i / 64);
            if old == 0 {
                self.memory[TOP] |= bit(i / 4096);
            }
        }
    }

    /// The lowest leaf word that is not 0. One must be.
    #[inline]
    fn find(&self) -> usize {
        let first = self.memory[MIDDLE];
        if first != 0 {
            return lowest(first);
        }
        let k = lowest(self.memory[TOP]);
        k * 64 + lowest(self.memory[MIDDLE + k])
    }

    /// Writes leaf word `j`, which was not 0.
    #[inline]
    fn settle(&mut self, j: usize, left: u64) {
        let at = self.leaves() + j;
        self.memory[at] = left;
        if left == 0 {
            self.memory[MIDDLE + j / 64] ^= bit(j);
            if self.memory[MIDDLE + j / 64] == 0 {
                self.memory[TOP] ^= bit(j / 64);
            }
        }
    }

    /// Takes the lowest slot of leaf word `j`, whose free slots are `left`.
    #[inline]
    fn hand(&mut self, j: usize, left: u64) -> u64 {
        let i = j * 64 + lowest(left);
        let word = self.memory[SLOTS + i];
        self.memory[SLOTS + i] = word + 1;
        (word << 15) | i as u64
    }

    /// Takes one slot.
    #[inline(never)]
    pub(crate) fn take(&mut self) -> Option<u64> {
        if self.memory[TOP] == 0 {
            return None;
        }
        let j = self.find();
        let left = self.memory[self.leaves() + j];
        let handle = self.hand(j, left);
        self.settle(j, left & (left - 1));
        Some(handle)
    }

    /// Takes up to `most` slots; their handles are in [`Self::batch`].
    #[inline(never)]
    pub(crate) fn take_many(&mut self, most: usize) -> Option<usize> {
        let most = most.min(self.batch);
        let base = self.leaves() + self.capacity.div_ceil(64);
        if most != 0 && self.memory[TOP] == 0 {
            return None;
        }
        let mut taken = 0;
        while taken < most && self.memory[TOP] != 0 {
            let j = self.find();
            let mut left = self.memory[self.leaves() + j];
            while taken < most && left != 0 {
                self.memory[base + taken] = self.hand(j, left);
                left &= left - 1;
                taken += 1;
            }
            self.settle(j, left);
        }
        Some(taken)
    }

    /// Takes `length` slots side by side in one leaf word; their handles are in
    /// [`Self::batch`]. The error is whether there can be no such run.
    #[inline(never)]
    pub(crate) fn take_run(&mut self, length: usize) -> Result<usize, bool> {
        if length == 0 || length > self.batch.min(64) {
            return Err(true);
        }
        let base = self.leaves() + self.capacity.div_ceil(64);
        for j in 0..self.capacity.div_ceil(64) {
            let mut starts = self.memory[self.leaves() + j];
            let mut found = 1;
            while starts != 0 && found < length {
                let more = found.min(length - found);
                starts &= starts >> more;
                found += more;
            }
            if starts != 0 {
                let first = j * 64 + lowest(starts);
                for taken in 0..length {
                    self.memory[base + taken] = self.issue_at(first + taken);
                }
                return Ok(length);
            }
        }
        Err(false)
    }

    /// Takes slot `i`, which is free.
    #[inline]
    fn issue_at(&mut self, i: usize) -> u64 {
        let leaf = self.leaves() + i / 64;
        self.memory[leaf] ^= bit(i);
        if self.memory[leaf] == 0 {
            self.memory[MIDDLE + i / 4096] ^= bit(i / 64);
            if self.memory[MIDDLE + i / 4096] == 0 {
                self.memory[TOP] ^= bit(i / 4096);
            }
        }
        let word = self.memory[SLOTS + i];
        self.memory[SLOTS + i] = word + 1;
        (word << 15) | i as u64
    }

    /// The handles of the last batch.
    pub(crate) fn batch(&self) -> &[u64] {
        &self.memory[self.leaves() + self.capacity.div_ceil(64)..]
    }

    /// The slot a handle names, if it is held under that handle.
    #[inline(never)]
    pub(crate) fn resolve(&self, handle: u64) -> Option<usize> {
        let i = (handle & 0xffff) as usize;
        (i < self.capacity && self.memory[SLOTS + i] == (handle >> 16) * 2 + 1).then_some(i)
    }

    /// Gives back the slot a handle names, if it is held under that handle.
    #[inline(never)]
    pub(crate) fn release(&mut self, handle: u64) -> Option<()> {
        let i = self.resolve_inline(handle)?;
        self.give_back(i);
        Some(())
    }

    /// Gives back the slots that these handles name, and counts them. It needs no copy of
    /// them, and works on a copy of one leaf word, as the core does.
    #[inline(never)]
    pub(crate) fn release_handles(&mut self, handles: &[Handle]) -> usize {
        let mut released = 0;
        let mut j = 0;
        let mut free = self.memory[self.leaves()];
        for handle in handles {
            let Some(i) = self.resolve_inline(handle.to_raw()) else {
                continue;
            };
            if i / 64 != j {
                self.record(j, free);
                j = i / 64;
                free = self.memory[self.leaves() + j];
            }
            if self.end(i) {
                free |= bit(i);
            }
            released += 1;
        }
        self.record(j, free);
        released
    }

    /// Writes leaf word `j`, whose free slots were some of `free`.
    #[inline]
    fn record(&mut self, j: usize, free: u64) {
        let leaf = self.leaves() + j;
        let old = self.memory[leaf];
        self.memory[leaf] = free;
        if old == 0 && free != 0 {
            let old = self.memory[MIDDLE + j / 64];
            self.memory[MIDDLE + j / 64] = old | bit(j);
            if old == 0 {
                self.memory[TOP] |= bit(j / 64);
            }
        }
    }

    /// Gives back every held slot.
    #[inline(never)]
    pub(crate) fn release_all(&mut self) {
        for i in 0..self.capacity {
            if self.memory[SLOTS + i] & 1 != 0 {
                self.give_back(i);
            }
        }
    }

    /// Ends a handle and keeps its slot out of use.
    #[inline(never)]
    pub(crate) fn close(&mut self, handle: u64) -> Option<()> {
        let i = self.resolve_inline(handle)?;
        self.memory[SLOTS + i] = CLOSED + (handle >> 16) * 2;
        Some(())
    }

    /// Lets the slot that was closed under this handle be handed out again.
    #[inline(never)]
    pub(crate) fn reuse(&mut self, handle: u64) -> Option<()> {
        let i = (handle & 0xffff) as usize;
        let generation = handle >> 16;
        if i >= self.capacity || self.memory[SLOTS + i] != CLOSED + generation * 2 {
            return None;
        }
        self.memory[SLOTS + i] = generation * 2 + 1;
        self.give_back(i);
        Some(())
    }

    /// The first slot from `from` on that is held or closed: whether it is closed, and its
    /// handle.
    #[inline(never)]
    pub(crate) fn next_used(&self, from: usize) -> Option<(bool, u64)> {
        if from >= self.capacity {
            return None;
        }
        if let Some(used) = self.used(from) {
            return Some(used);
        }
        let mut j = from / 64;
        let mut out = !self.memory[self.leaves() + j] & (u64::MAX << (from % 64));
        loop {
            while out != 0 {
                let i = j * 64 + lowest(out);
                if i >= self.capacity {
                    return None;
                }
                if let Some(used) = self.used(i) {
                    return Some(used);
                }
                out &= out - 1;
            }
            j += 1;
            if j * 64 >= self.capacity {
                return None;
            }
            out = !self.memory[self.leaves() + j];
        }
    }

    /// What [`Self::next_used`] says of slot `i`, if it is held or closed.
    #[inline]
    fn used(&self, i: usize) -> Option<(bool, u64)> {
        let word = self.memory[SLOTS + i];
        let closed = word >= CLOSED;
        (closed || word & 1 != 0).then_some((closed, ((word >> 1) << 16) | i as u64))
    }

    /// Gives back slot `i`, which is held.
    #[inline]
    fn give_back(&mut self, i: usize) {
        if self.end(i) {
            self.raise(i);
        }
    }

    /// Ends the holding of slot `i`, and says whether it is free now or retired.
    #[inline]
    fn end(&mut self, i: usize) -> bool {
        let word = self.memory[SLOTS + i];
        let last = word == (self.memory[LIMITS] >> 16) * 2 + 1;
        self.memory[SLOTS + i] = if last { RETIRED } else { word + 1 };
        !last
    }

    /// The slot a ticket names.
    #[inline(never)]
    pub(crate) fn resolve_ticket(&self, name: u64, handle: u64) -> Option<usize> {
        if self.memory[NAME] != name {
            return None;
        }
        self.resolve_inline(handle)
    }

    /// Gives back the slot a ticket names.
    #[inline(never)]
    pub(crate) fn release_ticket(&mut self, name: u64, handle: u64) -> Option<()> {
        if self.memory[NAME] != name {
            return None;
        }
        self.release(handle)
    }

    /// Closes the slot a ticket names.
    #[inline(never)]
    pub(crate) fn close_ticket(&mut self, name: u64, handle: u64) -> Option<()> {
        if self.memory[NAME] != name {
            return None;
        }
        self.close(handle)
    }

    /// Lets the slot closed under a ticket be taken again.
    #[inline(never)]
    pub(crate) fn reuse_ticket(&mut self, name: u64, handle: u64) -> Option<()> {
        if self.memory[NAME] != name {
            return None;
        }
        self.reuse(handle)
    }

    /// [`Self::resolve`], for use inside another call.
    #[inline]
    fn resolve_inline(&self, handle: u64) -> Option<usize> {
        let i = (handle & 0xffff) as usize;
        (i < self.capacity && self.memory[SLOTS + i] == (handle >> 16) * 2 + 1).then_some(i)
    }
}
