// SPDX-License-Identifier: MIT
//! The pool's operations written directly in Rust, to compare instruction counts
//! with. It uses the core's own layout and algorithm, is safe Rust and proves
//! nothing. Nothing but this test program may use it.

/// Where the parts are; see `Cada.Core.Pool`.
const TOP: usize = 4;
const MIDDLE: usize = 5;
const SLOTS: usize = 21;

/// The word that holds the last generation above 16 bits.
const LIMITS: usize = 3;

/// The word of a retired slot.
const RETIRED: u64 = 1 << 49;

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
    /// Starts a pool with every slot free and the generations from `first` to `last`.
    pub(crate) fn start(
        memory: &'a mut [u64],
        capacity: usize,
        batch: usize,
        (first, last): (u64, u64),
    ) -> Self {
        memory.fill(0);
        memory[LIMITS] = last << 16;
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

    /// Takes the lowest free slot.
    #[inline]
    fn issue(&mut self) -> Option<u64> {
        let top = self.memory[TOP];
        if top == 0 {
            return None;
        }
        let k = lowest(top);
        let middle = self.memory[MIDDLE + k];
        let j = k * 64 + lowest(middle);
        let at = self.leaves() + j;
        let leaf = self.memory[at];
        let i = j * 64 + lowest(leaf);
        self.memory[at] = leaf & (leaf - 1);
        if leaf & (leaf - 1) == 0 {
            self.memory[MIDDLE + k] = middle & (middle - 1);
            if middle & (middle - 1) == 0 {
                self.memory[TOP] = top & (top - 1);
            }
        }
        let word = self.memory[SLOTS + i];
        self.memory[SLOTS + i] = word + 1;
        Some((word << 15) | i as u64)
    }

    /// Takes one slot.
    #[inline(never)]
    pub(crate) fn take(&mut self) -> Option<u64> {
        self.issue()
    }

    /// Takes up to `most` slots; their handles are in [`Self::batch`].
    #[inline(never)]
    pub(crate) fn take_many(&mut self, most: usize) -> Option<usize> {
        let most = most.min(self.batch);
        let base = self.leaves() + self.capacity.div_ceil(64);
        if most != 0 && self.memory[TOP] == 0 {
            return None;
        }
        for taken in 0..most {
            match self.issue() {
                Some(handle) => self.memory[base + taken] = handle,
                None => return Some(taken),
            }
        }
        Some(most)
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

    /// Gives back every held slot.
    #[inline(never)]
    pub(crate) fn release_all(&mut self) {
        for i in 0..self.capacity {
            if self.memory[SLOTS + i] & 1 != 0 {
                self.give_back(i);
            }
        }
    }

    /// Gives back slot `i`, which is held.
    #[inline]
    fn give_back(&mut self, i: usize) {
        let word = self.memory[SLOTS + i];
        let last = word == (self.memory[LIMITS] >> 16) * 2 + 1;
        self.memory[SLOTS + i] = if last { RETIRED } else { word + 1 };
        if !last {
            self.raise(i);
        }
    }

    /// [`Self::resolve`], for use inside another call.
    #[inline]
    fn resolve_inline(&self, handle: u64) -> Option<usize> {
        let i = (handle & 0xffff) as usize;
        (i < self.capacity && self.memory[SLOTS + i] == (handle >> 16) * 2 + 1).then_some(i)
    }
}
