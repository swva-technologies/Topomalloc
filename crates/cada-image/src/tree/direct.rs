// SPDX-License-Identifier: MIT
//! The block tree's operations written directly in Rust, to compare instruction
//! counts with. It uses the core's own layout and algorithm, is safe Rust and
//! proves nothing. Nothing but this test program may use it.

use cada_tree::{Extent, Leaf, Step};

/// A root: where it starts, its order above the smallest block's, and where its
/// tree is.
#[derive(Clone, Copy)]
pub(crate) struct Root {
    pub(crate) offset: u64,
    pub(crate) level: u32,
    pub(crate) at: usize,
}

/// Where the parts are; see `Cada.Core.BlockTree`.
const SMALLEST: usize = 4;
const COUNT: usize = 5;
const TABLE: usize = 6;

/// What a node is, in the top two bits of its word.
const FREE: u64 = 1;
pub(crate) const LIVE: u64 = 2;
const DIVIDED: u64 = 3;

/// A block tree in the caller's memory, like `cada_tree::BlockTree`.
pub(crate) struct Direct<'a> {
    pub(crate) memory: &'a mut [u64],
}

/// The word of a free block of this level.
const fn free_word(level: u32) -> u64 {
    FREE << 62 | 0x8000_0001 << level
}

/// The word of a divided node of this level, from its halves.
const fn join(lower: u64, upper: u64, level: u32) -> u64 {
    DIVIDED << 62
        | (lower | upper) & !(3 << 62)
        | ((lower & upper) >> (30 + level) & 1) << (31 + level)
}

/// What a node is.
pub(crate) const fn tag(word: u64) -> u64 {
    word >> 62
}

impl<'a> Direct<'a> {
    /// Starts a tree with every root free. The roots must be a configuration.
    pub(crate) fn start(memory: &'a mut [u64], smallest: u32, roots: &[Extent]) -> Self {
        memory.fill(0);
        memory[SMALLEST] = smallest.into();
        memory[COUNT] = roots.len() as u64;
        let mut at = TABLE + 3 * roots.len();
        for (r, root) in roots.iter().enumerate() {
            let level = root.order - smallest;
            memory[TABLE + 3 * r] = root.offset;
            memory[TABLE + 3 * r + 1] = level.into();
            memory[TABLE + 3 * r + 2] = at as u64;
            memory[at + 1] = free_word(level);
            at += 2 << level;
        }
        Self { memory }
    }

    /// Starts a tree with a block of each of these orders taken, and writes where
    /// each is.
    pub(crate) fn place(
        memory: &'a mut [u64],
        smallest: u32,
        roots: &[Extent],
        orders: &[u32],
        offsets: &mut [u64],
    ) -> Option<Self> {
        let mut tree = Self::start(memory, smallest, roots);
        for order in (0..64).rev() {
            for (offset, _) in offsets.iter_mut().zip(orders).filter(|(_, &o)| o == order) {
                *offset = tree.take(order)?.offset;
            }
        }
        orders.iter().all(|&o| o < 64).then_some(tree)
    }

    /// Starts a tree that has these leaves. A refusal says whether they all fit, and
    /// so leave part of the roots out.
    #[inline(never)]
    pub(crate) fn rebuild(
        memory: &'a mut [u64],
        smallest: u32,
        roots: &[Extent],
        leaves: &[Leaf],
    ) -> Result<Self, bool> {
        let mut tree = Self::start(memory, smallest, roots);
        let top = roots.iter().map(|r| r.order).max().unwrap_or(0);
        for leaf in leaves {
            let extent = leaf.extent();
            for order in (extent.order.saturating_add(1)..=top).rev() {
                let offset = extent.offset >> order << order;
                tree.commit(Step::Split(Extent { offset, order }));
            }
            if !tree.commit(Step::Take(extent)) {
                return Err(false);
            }
        }
        if tree.plan(smallest).is_some() {
            return Err(true);
        }
        for leaf in leaves.iter().filter(|leaf| !leaf.is_held()) {
            tree.release(leaf.extent());
        }
        Ok(tree)
    }

    #[inline]
    pub(crate) fn smallest(&self) -> u32 {
        self.memory[SMALLEST] as u32
    }

    #[inline]
    fn root(&self, r: usize) -> Root {
        Root {
            offset: self.memory[TABLE + 3 * r],
            level: self.memory[TABLE + 3 * r + 1] as u32,
            at: self.memory[TABLE + 3 * r + 2] as usize,
        }
    }

    /// The root that has this offset.
    #[inline]
    pub(crate) fn root_of(&self, offset: u64) -> Option<Root> {
        (0..self.memory[COUNT] as usize)
            .map(|r| self.root(r))
            .find(|root| {
                offset
                    .checked_sub(root.offset)
                    .is_some_and(|d| d >> (root.level + self.smallest()) == 0)
            })
    }

    /// The word at the top of root `r`.
    #[inline]
    fn top(&self, r: usize) -> u64 {
        self.memory[self.root(r).at + 1]
    }

    /// The first root whose top word has this bit.
    #[inline]
    fn first_with(&self, bit: u32) -> Option<Root> {
        (0..self.memory[COUNT] as usize)
            .find(|&r| self.top(r) >> bit & 1 != 0)
            .map(|r| self.root(r))
    }

    /// The first node of level `to` that this bit leads to, its number and offset.
    #[inline]
    fn descend(&self, root: Root, bit: u32, to: u32) -> (usize, u64) {
        let (mut node, mut level, mut offset) = (1, root.level, root.offset);
        while level > to {
            level -= 1;
            node *= 2;
            if self.memory[root.at + node] >> bit & 1 == 0 {
                node += 1;
                offset += 1 << (level + self.smallest());
            }
        }
        (node, offset)
    }

    /// The next step towards a block of this order.
    #[inline(never)]
    pub(crate) fn plan(&mut self, order: u32) -> Option<Step> {
        let smallest = self.smallest();
        let level = order.checked_sub(smallest).filter(|&l| l <= 30)?;
        let all = (0..self.memory[COUNT] as usize).fold(0, |all, r| all | self.top(r));
        let large = (all & 0x7fff_ffff) >> level << level;
        if large != 0 {
            let found = large.trailing_zeros();
            let root = self.first_with(found)?;
            let (_, offset) = self.descend(root, found, found);
            let extent = Extent {
                offset,
                order: found + smallest,
            };
            return Some(if found == level {
                Step::Take(extent)
            } else {
                Step::Split(extent)
            });
        }
        let root = self.first_with(31 + level)?;
        let (node, offset) = self.descend(root, 31 + level, level);
        self.first_merge(root, node, offset, level)
    }

    /// The first merge inside a node of a wholly free region.
    #[inline]
    fn first_merge(
        &self,
        root: Root,
        mut node: usize,
        mut offset: u64,
        mut level: u32,
    ) -> Option<Step> {
        let smallest = self.smallest();
        while level > 0 {
            let (lower, upper) = (
                tag(self.memory[root.at + 2 * node]),
                tag(self.memory[root.at + 2 * node + 1]),
            );
            if lower == FREE && upper == FREE {
                return Some(Step::Merge(Extent {
                    offset,
                    order: level + smallest,
                }));
            }
            level -= 1;
            node *= 2;
            if lower != DIVIDED {
                node += 1;
                offset += 1 << (level + smallest);
            }
        }
        None
    }

    /// How many blocks are divided at a node of this level and below it, or `limit` if
    /// there are more.
    #[inline]
    fn merges_in(&self, root: Root, node: usize, level: u32, limit: u64) -> u64 {
        let inside = Root { level, ..root };
        let mut merges = 0;
        let mut at = Some((node, level));
        while let Some((node, level)) = at {
            if tag(self.memory[root.at + node]) == DIVIDED {
                merges += 1;
                if merges >= limit {
                    return limit;
                }
                at = Some((2 * node, level - 1));
                continue;
            }
            at = Self::after(inside, node, level);
        }
        merges
    }

    /// The block of this order that takes the fewest merges, and how many.
    #[inline(never)]
    pub(crate) fn cheapest(&mut self, order: u32) -> Option<(Extent, u64)> {
        let step = self.plan(order)?;
        if let Step::Take(Extent { offset, .. }) | Step::Split(Extent { offset, .. }) = step {
            return Some((Extent { offset, order }, 0));
        }
        let wanted = order - self.smallest();
        let mut best = None;
        let mut least = u64::MAX;
        for r in 0..self.memory[COUNT] as usize {
            let root = self.root(r);
            let mut at = (wanted <= root.level).then_some((1, root.level));
            while let Some((node, level)) = at {
                if self.memory[root.at + node] >> (31 + wanted) & 1 != 0 {
                    if level > wanted {
                        at = Some((2 * node, level - 1));
                        continue;
                    }
                    let merges = self.merges_in(root, node, level, least);
                    if merges < least {
                        let across = (node - (1 << (root.level - level))) as u64;
                        let offset = root.offset + (across << order);
                        least = merges;
                        best = Some((Extent { offset, order }, merges));
                        if merges <= 1 {
                            return best;
                        }
                    }
                }
                at = Self::after(root, node, level);
            }
        }
        best
    }

    /// The next step towards taking exactly this block.
    #[inline(never)]
    pub(crate) fn plan_at(&mut self, block: Extent) -> Option<Step> {
        let smallest = self.smallest();
        let root = self.root_of(block.offset)?;
        let wanted = block.order.checked_sub(smallest)?;
        let distance = block.offset - root.offset;
        if wanted > root.level || distance >> block.order << block.order != distance {
            return None;
        }
        let (mut node, mut level) = (1, root.level);
        while level > wanted && tag(self.memory[root.at + node]) == DIVIDED {
            level -= 1;
            node = 2 * node + (distance >> (level + smallest) & 1) as usize;
        }
        let word = self.memory[root.at + node];
        if tag(word) == FREE {
            return Some(if level == wanted {
                Step::Take(block)
            } else {
                let order = level + smallest;
                let offset = root.offset + (distance >> order << order);
                Step::Split(Extent { offset, order })
            });
        }
        if level > wanted || word >> (31 + level) & 1 == 0 {
            return None;
        }
        self.first_merge(root, node, block.offset, level)
    }

    /// The first node after `node`, of this level, that is not below it, going up as
    /// far as needed.
    #[inline]
    fn after(root: Root, mut node: usize, mut level: u32) -> Option<(usize, u32)> {
        while level < root.level {
            if node & 1 == 0 {
                return Some((node + 1, level));
            }
            node /= 2;
            level += 1;
        }
        None
    }

    /// How many blocks of this level the wholly free regions hold.
    #[inline]
    fn room(&self, wanted: u32) -> u64 {
        let mut room = 0;
        for r in 0..self.memory[COUNT] as usize {
            let root = self.root(r);
            let mut at = (wanted <= root.level).then_some((1, root.level));
            while let Some((node, level)) = at {
                let word = self.memory[root.at + node];
                if word >> (31 + level) & 1 != 0 {
                    room += 1 << (level - wanted);
                } else if wanted < level && word << 2 >> (33 + wanted) != 0 {
                    at = Some((2 * node, level - 1));
                    continue;
                }
                at = Self::after(root, node, level);
            }
        }
        room
    }

    /// Whether this many blocks of each order, none below the smallest, can all be taken.
    #[inline(never)]
    pub(crate) fn fits(&self, wanted: &[u64; 64]) -> bool {
        let mut need = 0;
        for order in (self.smallest()..64).rev() {
            let count = wanted[order as usize];
            need *= 2;
            if count != 0 {
                let room = self.room(order - self.smallest());
                if count > room || need + count > room {
                    return false;
                }
                need += count;
            }
        }
        true
    }

    /// How many free blocks of this level there are.
    #[inline]
    fn leaves(&self, wanted: u32) -> u64 {
        let mut leaves = 0;
        for r in 0..self.memory[COUNT] as usize {
            let root = self.root(r);
            let mut at = (wanted <= root.level).then_some((1, root.level));
            while let Some((node, level)) = at {
                if self.memory[root.at + node] >> wanted & 1 != 0 {
                    if level > wanted {
                        at = Some((2 * node, level - 1));
                        continue;
                    }
                    leaves += 1;
                }
                at = Self::after(root, node, level);
            }
        }
        leaves
    }

    /// How many splits it takes to take this many blocks of each order, none below the
    /// smallest, or `None` if splits alone are not enough.
    #[inline(never)]
    pub(crate) fn splits(&self, wanted: &[u64; 64]) -> Option<u64> {
        let (mut need, mut splits) = (0_u64, 0);
        for order in self.smallest()..64 {
            let count = wanted[order as usize];
            if count != 0 || need != 0 {
                need = (count + need)
                    .saturating_sub(self.leaves(order - self.smallest()))
                    .div_ceil(2);
                splits += need;
            }
        }
        (need == 0).then_some(splits)
    }

    /// How many blocks are divided.
    #[inline(never)]
    pub(crate) fn divided(&self) -> u64 {
        let mut divided = 0;
        for r in 0..self.memory[COUNT] as usize {
            let root = self.root(r);
            let mut at = Some((1, root.level));
            while let Some((node, level)) = at {
                if tag(self.memory[root.at + node]) == DIVIDED {
                    divided += 1;
                    at = Some((2 * node, level - 1));
                    continue;
                }
                at = Self::after(root, node, level);
            }
        }
        divided
    }

    /// The most blocks that can ever be divided.
    #[inline(never)]
    pub(crate) fn most_divided(&self) -> u64 {
        (0..self.memory[COUNT] as usize)
            .map(|r| (1 << self.root(r).level) - 1)
            .sum()
    }

    /// The first merge that can be made.
    #[inline(never)]
    pub(crate) fn plan_merge(&mut self) -> Option<Step> {
        for r in 0..self.memory[COUNT] as usize {
            let root = self.root(r);
            let mut at = Some((1, root.level));
            while let Some((node, level)) = at {
                let word = self.memory[root.at + node];
                if level > 0 && tag(word) == DIVIDED && word << 2 >> 34 != 0 {
                    if tag(self.memory[root.at + 2 * node]) == FREE
                        && tag(self.memory[root.at + 2 * node + 1]) == FREE
                    {
                        let order = level + self.smallest();
                        let across = (node - (1 << (root.level - level))) as u64;
                        return Some(Step::Merge(Extent {
                            offset: root.offset + (across << order),
                            order,
                        }));
                    }
                    at = Some((2 * node, level - 1));
                    continue;
                }
                at = Self::after(root, node, level);
            }
        }
        None
    }

    /// Makes a step. False if it does not fit the tree.
    #[inline(never)]
    pub(crate) fn commit(&mut self, step: Step) -> bool {
        match step {
            Step::Take(b) => self.edit(b, |halves, word, _| {
                (tag(word) == FREE).then_some((LIVE << 62, halves))
            }),
            Step::Split(b) => self.edit(b, |halves, word, level| {
                halves?;
                let half = free_word(level.checked_sub(1)?);
                (tag(word) == FREE).then_some((join(half, half, level), Some((half, half))))
            }),
            Step::Merge(b) => self.edit(b, |halves, word, level| {
                let (lower, upper) = halves?;
                (tag(word) == DIVIDED && tag(lower) == FREE && tag(upper) == FREE)
                    .then_some((free_word(level), Some((0, 0))))
            }),
        }
    }

    /// Gives a block back. False if it is not live.
    #[inline(never)]
    pub(crate) fn release(&mut self, block: Extent) -> bool {
        self.edit(block, |halves, word, level| {
            (tag(word) == LIVE).then_some((free_word(level), halves))
        })
    }

    /// Changes the words of the node at `b` and its halves, then those above it.
    #[inline]
    #[allow(clippy::type_complexity)]
    fn edit(
        &mut self,
        b: Extent,
        change: impl FnOnce(Option<(u64, u64)>, u64, u32) -> Option<(u64, Option<(u64, u64)>)>,
    ) -> bool {
        let smallest = self.smallest();
        let Some(root) = self.root_of(b.offset) else {
            return false;
        };
        let Some(level) = b.order.checked_sub(smallest).filter(|&l| l <= root.level) else {
            return false;
        };
        let distance = b.offset - root.offset;
        if distance >> b.order << b.order != distance {
            return false;
        }
        let node = (1 << (root.level - level)) + (distance >> b.order) as usize;
        let halves = (level > 0).then(|| {
            (
                self.memory[root.at + 2 * node],
                self.memory[root.at + 2 * node + 1],
            )
        });
        let Some((word, new)) = change(halves, self.memory[root.at + node], level) else {
            return false;
        };
        if let Some((lower, upper)) = new {
            self.memory[root.at + 2 * node] = lower;
            self.memory[root.at + 2 * node + 1] = upper;
        }
        self.memory[root.at + node] = word;
        self.refresh(root, node, level);
        true
    }

    /// Takes a block of this order, making every step. All the splits are made at once.
    #[inline(never)]
    pub(crate) fn take(&mut self, order: u32) -> Option<Extent> {
        loop {
            let step = self.plan(order)?;
            if let Step::Split(block) = step {
                return self.carve(block, order);
            }
            if !self.commit(step) {
                return None;
            }
            if let Step::Take(extent) = step {
                return Some(extent);
            }
        }
    }

    /// Takes the first block of this order in a larger free one.
    #[inline(never)]
    fn carve(&mut self, block: Extent, order: u32) -> Option<Extent> {
        let smallest = self.smallest();
        let root = self.root_of(block.offset)?;
        let (mut level, last) = (block.order - smallest, order - smallest);
        let top =
            (1 << (root.level - level)) + ((block.offset - root.offset) >> block.order) as usize;
        let mut node = top;
        while level > last {
            let free = ((1_u64 << (level - last)) - 1) << last;
            self.memory[root.at + node] = DIVIDED << 62 | free << 31 | free;
            level -= 1;
            node *= 2;
            self.memory[root.at + node + 1] = free_word(level);
        }
        self.memory[root.at + node] = LIVE << 62;
        self.refresh(root, top, block.order - smallest);
        Some(Extent {
            offset: block.offset,
            order,
        })
    }

    /// Joins the words above a node of this level again.
    #[inline]
    fn refresh(&mut self, root: Root, mut node: usize, mut level: u32) {
        while level < root.level {
            level += 1;
            node /= 2;
            let lower = self.memory[root.at + 2 * node];
            let upper = self.memory[root.at + 2 * node + 1];
            self.memory[root.at + node] = join(lower, upper, level);
        }
    }
}
