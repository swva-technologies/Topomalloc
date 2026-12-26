// SPDX-License-Identifier: MIT
//! Who holds which block of memory: a buddy allocator over fixed regions, in
//! memory the caller supplies.
//!
//! The block tree is Lean code (`Cada.Core.BlockTree`), compiled and linked by
//! `build.rs`. `Cada.Refinement.BlockTree` proves that every call does what
//! `Cada.Spec.BlockTree` says: live blocks never overlap, every byte is live or
//! free, and a take is refused only when no block could be made. This crate
//! decides nothing. It passes words to the core and gives its answers types.
//!
//! A block is an offset and an order: it has `2^order` bytes and starts at a
//! multiple of its size. The tree never touches the memory it describes.
//!
//! When every split and merge needs the kernel, take one step at a time: ask for
//! a step, have the kernel do it, then commit it. A step that the kernel refused is
//! never committed, so the tree and the kernel agree.
//!
//! ```
//! use cada_tree::{BlockTree, Extent, Step};
//!
//! struct Guests; // names this tree, so no other tree's blocks fit it
//! # fn kernel_does(_: Step) -> bool { true }
//!
//! const ROOTS: [Extent; 1] = [Extent { offset: 0x4000_0000, order: 24 }];
//! const WORDS: usize = BlockTree::<Guests>::words(16, &ROOTS).unwrap(); // a constant
//! let mut memory = [0; WORDS];
//! let mut tree = BlockTree::<Guests>::start(&mut memory, 16, &ROOTS).unwrap();
//!
//! let block = loop {
//!     let step = tree.plan(20).unwrap();
//!     assert!(kernel_does(step));
//!     if let Some(block) = tree.commit(step).unwrap() {
//!         break block;
//!     }
//! };
//! assert_eq!(block.extent(), Extent { offset: 0x4000_0000, order: 20 });
//! tree.release(block).unwrap();
//! ```
//!
//! [`BlockTree::fits`] says, before the first kernel call, whether a whole list of
//! blocks can be had. After a yes, taking them largest first is refused by nothing but
//! the kernel. [`BlockTree::splits`] says how many splits that takes, for a caller that
//! spends something of its own on each. With time to spare, [`BlockTree::plan_merge`] names a merge to make.
//!
//! When no free block is large enough, `plan` merges the first region that is wholly free,
//! however finely it is divided. [`BlockTree::cheapest`] names the block that takes the
//! fewest merges instead, and [`BlockTree::plan_at`] gives the steps towards that block:
//!
//! ```
//! # use cada_tree::{BlockTree, Extent, Step};
//! # let mut memory = [0; 100];
//! # let roots = [Extent { offset: 0, order: 16 }];
//! # let mut tree = BlockTree::<()>::start(&mut memory, 12, &roots).unwrap();
//! # fn kernel_does(_: Step) -> bool { true }
//! let (extent, merges) = tree.cheapest(14).unwrap();
//! # assert_eq!(merges, 0);
//! let block = loop {
//!     let step = tree.plan_at(extent).unwrap();
//!     assert!(kernel_does(step));
//!     if let Some(block) = tree.commit(step).unwrap() {
//!         break block;
//!     }
//! };
//! assert_eq!(block.extent(), extent);
//! ```
//!
//! For a region the caller already owns, [`BlockTree::take`] makes all the steps, and
//! [`BlockTree::place`] starts a tree with a list of blocks already taken.
//!
//! After a restart, when the kernel still holds the blocks but the tree's memory is gone,
//! [`BlockTree::from_blocks`] makes the tree again from the list of the kernel's blocks.
//!
//! A block is given back by value, so giving it back twice does not compile:
//!
//! ```compile_fail,E0382
//! # use cada_tree::{BlockTree, Extent};
//! # let mut memory = [0; 100];
//! # let roots = [Extent { offset: 0, order: 12 }];
//! # let mut tree = BlockTree::<()>::start(&mut memory, 12, &roots).unwrap();
//! let block = tree.take(12).unwrap();
//! let _ = tree.release(block);
//! let _ = tree.release(block);
//! ```
//!
//! Neither does giving it to a tree with another name:
//!
//! ```compile_fail,E0308
//! # use cada_tree::{BlockTree, Extent};
//! # struct A;
//! # struct B;
//! # let (mut m, mut n) = ([0; 100], [0; 100]);
//! # let roots = [Extent { offset: 0, order: 12 }];
//! # let mut a = BlockTree::<A>::start(&mut m, 12, &roots).unwrap();
//! # let mut b = BlockTree::<B>::start(&mut n, 12, &roots).unwrap();
//! let block = a.take(12).unwrap();
//! let _ = b.release(block);
//! ```

#![no_std]
#![deny(missing_docs)]

use core::fmt;
use core::marker::PhantomData;

/// The linked core, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// The status word of a call that did what was asked.
const DONE: u64 = 0;
/// The status of an order below the smallest.
const BAD_ORDER: u64 = 2;
/// Where the statuses start in an answer that is otherwise a number.
const REFUSED: u64 = 1 << 63;
/// The status of a start that needs more memory.
const TOO_LITTLE: u64 = 6;
/// The status of a list of blocks that leaves part of the roots out.
const GAP: u64 = 7;

/// The words before the table of roots.
const HEADER: usize = 6;
/// The words of a root in the table.
const ROW: usize = 3;
/// The words of a demand: its order, and where its block's offset is written.
const DEMAND: usize = 2;

/// The numbers of the steps; see `Cada.Core.BlockTree.stepOf`.
const TAKE: u64 = 0;
const SPLIT: u64 = 1;
const MERGE: u64 = 2;
const RELEASE: u64 = 3;

/// A range of `2^order` bytes. It is only a description: holding one gives no
/// right to the bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Extent {
    /// Where it starts.
    pub offset: u64,
    /// The base-2 logarithm of its size.
    pub order: u32,
}

/// One step on the tree, for the kernel to do and then [`BlockTree::commit`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Step {
    /// Hand out this free block.
    Take(Extent),
    /// Divide this free block into its two halves.
    Split(Extent),
    /// Join the two free halves of this range into one block.
    Merge(Extent),
}

/// A block of the tree named `T`, held by whoever has this value. It is not
/// `Copy` or `Clone`, so it has one holder.
///
/// A block that is dropped stays taken: give it back with [`BlockTree::release`].
#[must_use = "a block that is dropped stays taken"]
pub struct Block<T> {
    extent: Extent,
    tree: PhantomData<fn() -> T>,
}

impl<T> Block<T> {
    const fn new(extent: Extent) -> Self {
        Self {
            extent,
            tree: PhantomData,
        }
    }

    /// Which bytes it is.
    #[must_use]
    pub const fn extent(&self) -> Extent {
        self.extent
    }
}

impl<T> fmt::Debug for Block<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Block").field(&self.extent).finish()
    }
}

/// Why there is no step towards a block, or no block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TakeError {
    /// The order is below the smallest block's.
    Order,
    /// No block of this order is free, and none can be made by splitting and
    /// merging what is free.
    Exhausted,
}

/// The step does not fit the tree as it is now: what it takes, splits or merges is
/// not free, or it splits a smallest block. From [`BlockTree::plan_at`]: the block is not
/// wholly free, or it is no block of the tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NotFree;

/// The block is not live in this tree. This happens only to a block of another
/// tree with the same name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NotLive;

/// Why a block tree did not start.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StartError {
    /// The roots are not a configuration: each must be aligned to its size, no
    /// smaller than the smallest block, and entirely above the one before it. Or
    /// they are over the limits: 65,536 roots, orders below 64, and at most 30
    /// orders from the smallest block to a root.
    Config,
    /// The memory is smaller than this many words.
    Memory(usize),
}

/// Why [`BlockTree::place`] did not start a tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlaceError {
    /// The tree itself does not start.
    Start(StartError),
    /// There is no way to place all the blocks, or one is smaller than the smallest
    /// block.
    Demands,
}

/// A block that is not divided, as [`BlockTree::from_blocks`] reads it: which bytes it is,
/// and whether it is held or free.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct Leaf([u64; 2]);

impl Leaf {
    /// A block that somebody holds.
    #[must_use]
    pub const fn held(extent: Extent) -> Self {
        Self([extent.offset, (extent.order as u64) << 1 | 1])
    }

    /// A free block.
    #[must_use]
    pub const fn free(extent: Extent) -> Self {
        Self([extent.offset, (extent.order as u64) << 1])
    }

    /// Which bytes it is.
    #[must_use]
    pub const fn extent(&self) -> Extent {
        let [offset, order] = self.0;
        Extent {
            offset,
            order: (order >> 1) as u32,
        }
    }

    /// Whether somebody holds it.
    #[must_use]
    pub const fn is_held(&self) -> bool {
        self.0[1] & 1 == 1
    }
}

/// Why [`BlockTree::from_blocks`] did not make a tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RebuildError {
    /// The tree itself does not start.
    Start(StartError),
    /// A block is not aligned to its size, is smaller than the smallest block, is not
    /// inside a root, or overlaps another block of the list.
    Misfit,
    /// The blocks leave part of a root out.
    Gap,
}

/// A block tree. `T` names it, so that a block of one tree cannot be given to
/// another; give each tree a type of its own.
pub struct BlockTree<'a, T> {
    /// What the core left behind: always a well-formed block tree.
    memory: &'a mut [u64],
    name: PhantomData<fn() -> T>,
}

impl<'a, T> BlockTree<'a, T> {
    /// How many words of memory a tree over these roots needs, when its smallest
    /// block has order `min_order`. `None` if the roots are over the limits.
    ///
    /// This is a constant, so that it can be the length of an array. The core works the
    /// number out for itself when it starts, and does not rely on this.
    #[must_use]
    pub const fn words(min_order: u32, roots: &[Extent]) -> Option<usize> {
        if roots.len() > 65_536 {
            return None;
        }
        let mut words = HEADER + roots.len() * ROW;
        let mut rest = roots;
        while let [root, others @ ..] = rest {
            // At most 30 orders between the smallest block and a root, and so 2^31 words.
            if root.order > 63 || root.order < min_order || root.order - min_order > 30 {
                return None;
            }
            let Some(levels) = 1_usize.checked_shl(root.order - min_order + 1) else {
                return None;
            };
            let Some(sum) = words.checked_add(levels) else {
                return None;
            };
            words = sum;
            rest = others;
        }
        Some(words)
    }

    /// Starts a tree with every root one free block. The roots are in order of
    /// offset. What the memory held does not matter.
    pub fn start(
        memory: &'a mut [u64],
        min_order: u32,
        roots: &[Extent],
    ) -> Result<Self, StartError> {
        let words = Self::words(min_order, roots).ok_or(StartError::Config)?;
        let memory = memory.get_mut(..words).ok_or(StartError::Memory(words))?;
        let table = memory.get_mut(HEADER..).unwrap_or_default();
        for (row, root) in table.chunks_exact_mut(ROW).zip(roots) {
            if let [offset, order, _] = row {
                *offset = root.offset;
                *order = root.order.into();
            }
        }
        // SAFETY: `memory` is ours alone for `'a`, has exactly the length given
        // here, and `words` is never below the 6 words of the header. That is all
        // `Roots` asks; the core checks the rest.
        unsafe {
            linked::cada_tree_start(
                min_order.into(),
                roots.len() as u64,
                memory.len() as u64,
                memory.as_mut_ptr(),
            );
        }
        let tree = Self {
            memory,
            name: PhantomData,
        };
        match tree.word(0) {
            DONE => Ok(tree),
            TOO_LITTLE => Err(StartError::Memory(
                usize::try_from(tree.word(1)).unwrap_or(usize::MAX),
            )),
            _ => Err(StartError::Config),
        }
    }

    /// The next step towards a block of this order. It changes nothing.
    ///
    /// Committing each step and asking again reaches [`Step::Take`]. The steps
    /// before it are splits of the smallest free block that is large enough, or,
    /// when there is none, merges of the first region that is wholly free.
    pub fn plan(&mut self, order: u32) -> Result<Step, TakeError> {
        // SAFETY: `memory` holds a well-formed block tree: `start` made one, every
        // call of the core leaves one (`Cada.Core.BlockTree.BlockTree.wf`), and
        // nothing else writes to it. It is borrowed mutably for the call.
        unsafe { linked::cada_tree_plan(self.memory.as_mut_ptr(), order.into()) };
        self.refused()?;
        Ok(self.planned())
    }

    /// The block of this order that can be made free with the fewest merges, and how many
    /// that takes. It changes nothing.
    ///
    /// No sequence of steps makes a block of this order free with fewer merges unless a
    /// block is given back. The first block wins among equals. When a free block is large
    /// enough, this is the first part of the one that [`plan`](Self::plan) uses, and takes no merge.
    ///
    /// [`plan_at`](Self::plan_at) gives the steps that take it. This is refused exactly
    /// when `plan` is.
    ///
    /// If merges are needed, it passes over the divided blocks that are wholly free, but
    /// stops counting in a region that has as many as the best so far.
    pub fn cheapest(&mut self, order: u32) -> Result<(Extent, u64), TakeError> {
        // SAFETY: as in `plan`.
        unsafe { linked::cada_tree_cheapest(self.memory.as_mut_ptr(), order.into()) };
        self.refused()?;
        Ok((self.answer(), self.word(1)))
    }

    /// The next step towards taking exactly this block. It changes nothing.
    ///
    /// Committing each step and asking again reaches [`Step::Take`] of this block. The
    /// steps before it are the splits of the free block around it, or the merges inside it.
    /// It is refused exactly when a byte of the block is taken, or when the block is not
    /// aligned to its size, smaller than the smallest block or not inside a root.
    pub fn plan_at(&mut self, block: Extent) -> Result<Step, NotFree> {
        // SAFETY: as in `plan`.
        unsafe {
            linked::cada_tree_plan_at(self.memory.as_mut_ptr(), block.offset, block.order.into());
        }
        if self.word(0) == DONE {
            Ok(self.planned())
        } else {
            Err(NotFree)
        }
    }

    /// Records a step that the kernel has done. The block of a [`Step::Take`] is
    /// returned.
    ///
    /// Any step is accepted that fits the tree as it is now, whether or not
    /// [`plan`](Self::plan) proposed it. A refusal changes nothing.
    pub fn commit(&mut self, step: Step) -> Result<Option<Block<T>>, NotFree> {
        let (kind, extent) = match step {
            Step::Take(extent) => (TAKE, extent),
            Step::Split(extent) => (SPLIT, extent),
            Step::Merge(extent) => (MERGE, extent),
        };
        if self.step(kind, extent) {
            Ok((kind == TAKE).then(|| Block::new(extent)))
        } else {
            Err(NotFree)
        }
    }

    /// Takes a block of this order, making every step itself. Use it only where
    /// no step needs the kernel. A refusal changes nothing.
    pub fn take(&mut self, order: u32) -> Result<Block<T>, TakeError> {
        // SAFETY: as in `plan`.
        unsafe { linked::cada_tree_take(self.memory.as_mut_ptr(), order.into()) };
        self.refused()?;
        Ok(Block::new(self.answer()))
    }

    /// Whether all these blocks could be taken now, one after the other.
    /// `wanted[order]` is how many of that order. It takes nothing and changes nothing.
    ///
    /// A yes stays true while the blocks are taken largest first, whatever splits and
    /// merges that needs, as long as nothing else is taken. A no means that no choice of
    /// blocks would do.
    ///
    /// It passes over the free blocks once for each order that is wanted.
    pub fn fits(&self, wanted: &[u64; 64]) -> Result<(), TakeError> {
        // SAFETY: `memory` holds a well-formed block tree, as in `plan`, and `wanted`
        // has the 64 words `Wanted` asks for. Both are borrowed for the call, and it
        // only reads them.
        let status = unsafe { linked::cada_tree_fits(self.memory.as_ptr(), wanted.as_ptr()) };
        Self::outcome(status)
    }

    /// How many splits it takes to take all these blocks now without a merge.
    /// `wanted[order]` is how many of that order. It takes nothing and changes nothing.
    ///
    /// The number is exact, in whatever order the blocks are taken, as long as nothing else
    /// is taken or given back: [`plan`](Self::plan) then asks for exactly this many splits
    /// and for no merge.
    ///
    /// [`TakeError::Exhausted`] means that splits alone are not enough.
    /// [`fits`](Self::fits) says whether merges would help. After a yes from it, make
    /// merges with [`plan_merge`](Self::plan_merge) until this gives a number, which it does
    /// at the latest when no merge is left.
    ///
    /// It passes over the free blocks once for each order that is wanted or divided.
    pub fn splits(&self, wanted: &[u64; 64]) -> Result<u64, TakeError> {
        // SAFETY: as in `fits`.
        let answer = unsafe { linked::cada_tree_splits(self.memory.as_ptr(), wanted.as_ptr()) };
        match answer.checked_sub(REFUSED) {
            None => Ok(answer),
            Some(status) => Err(Self::outcome(status).err().unwrap_or(TakeError::Exhausted)),
        }
    }

    /// How many blocks are divided now. A split adds one, a merge takes one away, and
    /// nothing else changes it. It is never more than [`most_divided`](Self::most_divided).
    ///
    /// It passes over every divided block, so a caller that asks often should count for
    /// itself.
    #[must_use]
    pub fn divided(&self) -> u64 {
        // SAFETY: as in `plan`, but borrowed for the call, which only reads.
        unsafe { linked::cada_tree_divided(self.memory.as_ptr()) }
    }

    /// The most blocks that can be divided at one time in this tree, however it is used.
    /// It is fixed when the tree starts, and costs one step for each root.
    #[must_use]
    pub fn most_divided(&self) -> u64 {
        // SAFETY: as in `divided`.
        unsafe { linked::cada_tree_most_divided(self.memory.as_ptr()) }
    }

    /// A merge that could be made now, or `None` if there is none. It changes nothing;
    /// have the kernel do the step, and then [`commit`](Self::commit) it.
    ///
    /// Merging is never needed: [`plan`](Self::plan) asks for a merge when a block needs
    /// one. Merges made earlier, in idle time, are steps that a later request does not
    /// have to wait for, but a small request may then need splits again.
    pub fn plan_merge(&mut self) -> Option<Step> {
        // SAFETY: as in `plan`.
        unsafe { linked::cada_tree_plan_merge(self.memory.as_mut_ptr()) };
        (self.word(0) == DONE).then(|| Step::Merge(self.answer()))
    }

    /// Gives a block back. It is merged with its neighbour only when a later
    /// request needs that.
    pub fn release(&mut self, block: Block<T>) -> Result<(), NotLive> {
        if self.step(RELEASE, block.extent) {
            Ok(())
        } else {
            Err(NotLive)
        }
    }

    /// How many words of memory [`place`](Self::place) needs for this many blocks.
    #[must_use]
    pub const fn words_to_place(min_order: u32, roots: &[Extent], blocks: usize) -> Option<usize> {
        let (Some(tree), Some(demands)) =
            (Self::words(min_order, roots), blocks.checked_mul(DEMAND))
        else {
            return None;
        };
        tree.checked_add(demands)
    }

    /// Starts a tree and takes a block of each of these orders, which may be listed
    /// in any order. It passes each block to `give` with its position in the list.
    ///
    /// This succeeds whenever any placement of the blocks exists. If it is refused,
    /// `give` was not called.
    pub fn place(
        memory: &'a mut [u64],
        min_order: u32,
        roots: &[Extent],
        orders: &[u32],
        mut give: impl FnMut(usize, Block<T>),
    ) -> Result<Self, PlaceError> {
        let config = PlaceError::Start(StartError::Config);
        let at = Self::words(min_order, roots).ok_or(config)?;
        let words = Self::words_to_place(min_order, roots, orders.len()).ok_or(config)?;
        let memory = memory
            .get_mut(..words)
            .ok_or(PlaceError::Start(StartError::Memory(words)))?;
        BlockTree::<T>::start(memory, min_order, roots).map_err(PlaceError::Start)?;
        let demands = memory.get_mut(at..).unwrap_or_default();
        for (demand, &order) in demands.chunks_exact_mut(DEMAND).zip(orders) {
            if let [wanted, _] = demand {
                *wanted = order.into();
            }
        }
        // SAFETY: `memory` is ours alone for `'a` and has exactly the length given
        // here. `start` left a well-formed block tree in it, and only words after its
        // trees were written since. The core checks the rest.
        unsafe {
            linked::cada_tree_place(
                memory.len() as u64,
                at as u64,
                orders.len() as u64,
                memory.as_mut_ptr(),
            );
        }
        let tree = Self {
            memory,
            name: PhantomData,
        };
        if tree.word(0) != DONE {
            return Err(PlaceError::Demands);
        }
        let demands = tree.memory.get(at..).unwrap_or_default();
        for (i, (demand, &order)) in demands.chunks_exact(DEMAND).zip(orders).enumerate() {
            if let &[_, offset] = demand {
                give(i, Block::new(Extent { offset, order }));
            }
        }
        Ok(tree)
    }

    /// Makes a tree again from the list of its undivided blocks, held and free, in any
    /// order. It passes each block that is held to `give` with its position in the list.
    /// The roots and the smallest order are those of the tree that is made again.
    ///
    /// It accepts a list exactly when every block is aligned to its size, no smaller than
    /// the smallest block and inside a root, no two overlap, and together they cover the
    /// roots. The tree then has exactly these blocks, so the list of any tree gives that
    /// tree back. If the list is refused, `give` was not called.
    ///
    /// It believes the list. Who holds a block is for the caller to know, and the caller
    /// must not have another [`Block`] for one that is given here.
    ///
    /// The tree needs [`words`](Self::words) of memory and nothing for the list. For each
    /// block this makes one step for each order between the block and the largest root.
    pub fn from_blocks(
        memory: &'a mut [u64],
        min_order: u32,
        roots: &[Extent],
        leaves: &[Leaf],
        mut give: impl FnMut(usize, Block<T>),
    ) -> Result<Self, RebuildError> {
        let tree = Self::start(memory, min_order, roots).map_err(RebuildError::Start)?;
        // SAFETY: `start` left a well-formed block tree in `memory`, which is borrowed
        // mutably for the call. A `Leaf` is two words, so `leaves` has the two words for
        // each that `Leaves` asks for. It is borrowed for the call, which only reads it.
        unsafe {
            linked::cada_tree_rebuild(
                leaves.len() as u64,
                leaves.as_ptr().cast(),
                tree.memory.as_mut_ptr(),
            );
        }
        match tree.word(0) {
            DONE => {}
            GAP => return Err(RebuildError::Gap),
            _ => return Err(RebuildError::Misfit),
        }
        for (i, leaf) in leaves.iter().enumerate().filter(|(_, leaf)| leaf.is_held()) {
            give(i, Block::new(leaf.extent()));
        }
        Ok(tree)
    }

    /// Commits a step by its number. False if it was refused.
    fn step(&mut self, kind: u64, extent: Extent) -> bool {
        // SAFETY: as in `plan`.
        unsafe {
            linked::cada_tree_commit(
                self.memory.as_mut_ptr(),
                kind,
                extent.offset,
                extent.order.into(),
            );
        }
        self.word(0) == DONE
    }

    /// Why the last plan or take was refused, if it was.
    fn refused(&self) -> Result<(), TakeError> {
        Self::outcome(self.word(0))
    }

    /// What a status says about taking blocks.
    fn outcome(status: u64) -> Result<(), TakeError> {
        match status {
            DONE => Ok(()),
            BAD_ORDER => Err(TakeError::Order),
            _ => Err(TakeError::Exhausted),
        }
    }

    /// The step that the last plan answered with.
    fn planned(&self) -> Step {
        let extent = self.answer();
        match self.word(1) {
            TAKE => Step::Take(extent),
            SPLIT => Step::Split(extent),
            _ => Step::Merge(extent),
        }
    }

    /// The block that the last plan or take answered with.
    fn answer(&self) -> Extent {
        Extent {
            offset: self.word(2),
            order: u32::try_from(self.word(3)).unwrap_or(u32::MAX),
        }
    }

    /// A word of the tree. Every tree has more than the four the core answers in.
    fn word(&self, i: usize) -> u64 {
        self.memory.get(i).copied().unwrap_or(u64::MAX)
    }
}

impl<T> fmt::Debug for BlockTree<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BlockTree")
            .field("min_order", &self.word(4))
            .field("roots", &self.word(5))
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use std::vec::Vec;

    const fn extent(offset: u64, order: u32) -> Extent {
        Extent { offset, order }
    }

    fn started<'a>(memory: &'a mut Vec<u64>, min: u32, roots: &[Extent]) -> BlockTree<'a, ()> {
        memory.resize(BlockTree::<()>::words(min, roots).unwrap(), 0xdead_beef);
        BlockTree::start(memory, min, roots).unwrap()
    }

    #[test]
    fn only_possible_trees_start() {
        let start = |min, roots: &[Extent]| {
            let mut memory = std::vec![7; 5000];
            BlockTree::<()>::start(&mut memory, min, roots).err()
        };
        assert_eq!(start(12, &[extent(0, 12), extent(4096, 12)]), None);
        assert_eq!(start(0, &[extent(u64::MAX, 0)]), None);
        assert_eq!(start(60, &[extent(1 << 63, 63)]), None);
        assert_eq!(start(12, &[]), None);
        for (min, roots) in [
            (12, [extent(4096, 12), extent(0, 12)]),    // out of order
            (12, [extent(0, 13), extent(4096, 12)]),    // overlap
            (12, [extent(0, 12), extent(0, 12)]),       // the same twice
            (12, [extent(0, 12), extent(4097, 12)]),    // not aligned
            (13, [extent(0, 13), extent(8192, 12)]),    // too small
            (12, [extent(0, 12), extent(1 << 43, 43)]), // too many orders
            (63, [extent(0, 63), extent(0, 64)]),       // too large
        ] {
            assert_eq!(start(min, &roots), Some(StartError::Config), "{roots:?}");
        }
        let many: Vec<Extent> = (0..65_537).map(|i| extent(i, 0)).collect();
        let mut memory = std::vec![0; 1 << 20];
        assert!(BlockTree::<()>::start(&mut memory, 0, &many[1..]).is_ok());
        assert_eq!(
            BlockTree::<()>::start(&mut memory, 0, &many).err(),
            Some(StartError::Config)
        );
    }

    #[test]
    fn little_memory_is_refused_and_nothing_past_the_end_is_touched() {
        let roots = [extent(0, 3), extent(8, 1)];
        assert_eq!(BlockTree::<()>::words(0, &roots), Some(6 + 6 + 16 + 4));
        for words in 0..32 {
            let mut memory = std::vec![0; words];
            assert_eq!(
                BlockTree::<()>::start(&mut memory, 0, &roots).err(),
                Some(StartError::Memory(32))
            );
        }
        let mut memory = [9; 34];
        let mut tree = BlockTree::<()>::start(&mut memory, 0, &roots).unwrap();
        while let Ok(block) = tree.take(0) {
            assert!(block.extent().offset < 10);
        }
        assert_eq!(memory[32..], [9, 9]);
    }

    #[test]
    fn steps_lead_to_a_block_and_back() {
        let mut memory = Vec::new();
        let mut tree = started(&mut memory, 12, &[extent(1 << 20, 14)]);
        let base = 1 << 20;
        assert_eq!(tree.plan(11), Err(TakeError::Order));
        assert_eq!(tree.plan(15), Err(TakeError::Exhausted));
        assert_eq!(tree.plan(12), Ok(Step::Split(extent(base, 14))));
        // A step that the kernel refused is not committed, and nothing changed.
        assert_eq!(tree.plan(12), Ok(Step::Split(extent(base, 14))));
        for order in [14, 13] {
            let step = tree.plan(12).unwrap();
            assert_eq!(step, Step::Split(extent(base, order)));
            assert!(tree.commit(step).unwrap().is_none());
        }
        let step = tree.plan(12).unwrap();
        assert_eq!(step, Step::Take(extent(base, 12)));
        let block = tree.commit(step).unwrap().unwrap();
        // The same step again would hand the block out twice.
        assert_eq!(tree.commit(step).err(), Some(NotFree));
        assert_eq!(
            tree.commit(Step::Split(extent(base, 12))).err(),
            Some(NotFree)
        );
        assert_eq!(
            tree.commit(Step::Merge(extent(base, 13))).err(),
            Some(NotFree)
        );
        assert_eq!(tree.plan(14), Err(TakeError::Exhausted));
        tree.release(block).unwrap();
        assert_eq!(tree.plan(14), Ok(Step::Merge(extent(base, 13))));
        assert_eq!(tree.take(14).unwrap().extent(), extent(base, 14));
    }

    #[test]
    fn a_block_of_another_tree_with_the_same_name_is_refused() {
        let (mut m, mut n) = (Vec::new(), Vec::new());
        let mut a = started(&mut m, 0, &[extent(0, 4)]);
        let mut b = started(&mut n, 0, &[extent(0, 4)]);
        let block = a.take(2).unwrap();
        assert_eq!(b.release(block), Err(NotLive));
    }

    #[test]
    fn a_list_that_fits_can_be_taken_largest_first() {
        let mut memory = Vec::new();
        let mut tree = started(&mut memory, 2, &[extent(0, 5), extent(32, 3)]);
        let wanted = |orders: &[usize]| {
            let mut counts = [0; 64];
            for &order in orders {
                counts[order] += 1;
            }
            counts
        };
        assert_eq!(tree.fits(&wanted(&[])), Ok(()));
        assert_eq!(tree.fits(&wanted(&[2, 5, 2])), Ok(()));
        assert_eq!(tree.fits(&wanted(&[5, 3, 2])), Err(TakeError::Exhausted));
        assert_eq!(tree.fits(&wanted(&[1])), Err(TakeError::Order));
        assert_eq!(tree.fits(&wanted(&[63])), Err(TakeError::Exhausted));
        assert_eq!(tree.fits(&[u64::MAX; 64]), Err(TakeError::Order));
        let mut many = [0; 64];
        many[2] = u64::MAX;
        assert_eq!(tree.fits(&many), Err(TakeError::Exhausted));
        // One small block leaves room for a 16-byte block, but not for two.
        let small = tree.take(2).unwrap();
        assert_eq!(small.extent(), extent(32, 2));
        let low = tree.take(2).unwrap();
        assert_eq!(low.extent(), extent(36, 2));
        let low = tree.take(2).unwrap();
        assert_eq!(low.extent(), extent(0, 2));
        assert_eq!(tree.fits(&wanted(&[4, 4])), Err(TakeError::Exhausted));
        assert_eq!(tree.fits(&wanted(&[4, 3, 2])), Ok(()));
        for order in [4, 3, 2] {
            assert!(tree.take(order).is_ok());
        }
        assert_eq!(tree.fits(&wanted(&[2])), Err(TakeError::Exhausted));
    }

    #[test]
    fn splits_are_known_before_they_are_made() {
        let mut memory = Vec::new();
        let roots = [extent(0, 5), extent(32, 3)];
        let mut tree = started(&mut memory, 0, &roots);
        assert_eq!(tree.most_divided(), 31 + 7);
        assert_eq!(started(&mut Vec::new(), 12, &[]).most_divided(), 0);
        let count = |orders: &[u32]| {
            let mut counts = [0; 64];
            for &order in orders {
                counts[order as usize] += 1;
            }
            counts
        };
        assert_eq!(tree.splits(&count(&[])), Ok(0));
        assert_eq!(tree.splits(&count(&[5, 3])), Ok(0));
        assert_eq!(tree.splits(&count(&[5, 5])), Err(TakeError::Exhausted));
        assert_eq!(tree.splits(&count(&[63])), Err(TakeError::Exhausted));
        assert_eq!(tree.splits(&[u64::MAX; 64]), Err(TakeError::Exhausted));
        // Every order in which these are taken needs the same splits.
        for orders in [[0, 2, 4, 1], [4, 2, 1, 0], [1, 0, 4, 2], [0, 1, 2, 4]] {
            let before = tree.divided();
            let expected = tree.splits(&count(&orders)).unwrap();
            let blocks = orders.map(|order| tree.take(order).unwrap());
            assert_eq!(tree.divided(), before + expected);
            for block in blocks {
                tree.release(block).unwrap();
            }
            while let Some(step) = tree.plan_merge() {
                let before = tree.divided();
                tree.commit(step).unwrap();
                assert_eq!(tree.divided() + 1, before);
            }
            assert_eq!(tree.divided(), 0);
        }
        // After a yes from `fits`, merges lead to a number.
        let blocks: Vec<_> = core::iter::from_fn(|| tree.take(0).ok()).collect();
        assert_eq!(tree.divided(), 38);
        for block in blocks {
            tree.release(block).unwrap();
        }
        assert_eq!(tree.fits(&count(&[4])), Ok(()));
        assert_eq!(tree.splits(&count(&[4])), Err(TakeError::Exhausted));
        while tree.splits(&count(&[4])).is_err() {
            let step = tree.plan_merge().unwrap();
            tree.commit(step).unwrap();
        }
        assert_eq!(tree.splits(&count(&[4])), Ok(0));
        let mut tree = started(&mut memory, 2, &roots);
        assert_eq!(tree.splits(&count(&[1])), Err(TakeError::Order));
        assert_eq!(tree.take(2).unwrap().extent(), extent(32, 2));
    }

    #[test]
    fn idle_merges_bring_the_tree_back_to_its_start() {
        let mut memory = Vec::new();
        let roots = [extent(0, 4), extent(16, 3), extent(64, 6)];
        let mut tree = started(&mut memory, 0, &roots);
        assert_eq!(tree.plan_merge(), None);
        let blocks: Vec<_> = core::iter::from_fn(|| tree.take(0).ok()).collect();
        assert_eq!(blocks.len(), 88);
        assert_eq!(tree.plan_merge(), None);
        for block in blocks {
            tree.release(block).unwrap();
        }
        let mut merges = 0;
        while let Some(step) = tree.plan_merge() {
            assert!(tree.commit(step).unwrap().is_none());
            merges += 1;
        }
        assert_eq!(merges, 15 + 7 + 63);
        for root in roots {
            assert_eq!(
                tree.commit(Step::Take(root)).unwrap().unwrap().extent(),
                root
            );
        }
    }

    /// Takes exactly this block, and says how many splits and merges that took.
    fn taken_at(tree: &mut BlockTree<'_, ()>, at: Extent) -> (Block<()>, u64, u64) {
        let (mut splits, mut merges) = (0, 0);
        loop {
            let step = tree.plan_at(at).unwrap();
            match step {
                Step::Take(_) => {}
                Step::Split(_) => splits += 1,
                Step::Merge(_) => merges += 1,
            }
            if let Some(block) = tree.commit(step).unwrap() {
                assert_eq!(block.extent(), at);
                return (block, splits, merges);
            }
        }
    }

    #[test]
    fn the_cheapest_region_is_merged_and_not_the_first() {
        let mut memory = Vec::new();
        let mut tree = started(&mut memory, 0, &[extent(0, 9), extent(512, 9)]);
        let mut blocks: Vec<_> = core::iter::from_fn(|| tree.take(0).ok()).collect();
        for block in blocks.drain(..512) {
            tree.release(block).unwrap();
        }
        drop(blocks);
        // Only the first root is free, and all of it is in single bytes.
        assert_eq!(tree.cheapest(9), Ok((extent(0, 9), 511)));
        assert_eq!(tree.cheapest(4), Ok((extent(0, 4), 15)));
        assert_eq!(tree.cheapest(0), Ok((extent(0, 0), 0)));
        // Merge most of its upper half, so that one merge is left there.
        let (upper, splits, merges) = taken_at(&mut tree, extent(256, 8));
        assert_eq!((splits, merges), (0, 255));
        tree.release(upper).unwrap();
        tree.commit(Step::Split(extent(256, 8))).unwrap();
        // `plan` still starts with the first region.
        assert_eq!(tree.plan(8), Ok(Step::Merge(extent(0, 1))));
        assert_eq!(tree.cheapest(8), Ok((extent(256, 8), 1)));
        let (block, splits, merges) = taken_at(&mut tree, extent(256, 8));
        assert_eq!((splits, merges), (0, 1));
        assert_eq!(tree.cheapest(8), Ok((extent(0, 8), 255)));
        assert_eq!(tree.cheapest(9), Err(TakeError::Exhausted));
        tree.release(block).unwrap();
        assert_eq!(tree.cheapest(9), Ok((extent(0, 9), 256)));
    }

    #[test]
    fn a_chosen_block_is_taken_or_refused() {
        let mut memory = Vec::new();
        let mut tree = started(&mut memory, 1, &[extent(32, 5), extent(64, 3)]);
        let (block, splits, merges) = taken_at(&mut tree, extent(44, 2));
        assert_eq!((splits, merges), (3, 0));
        for wrong in [
            extent(44, 2),        // taken
            extent(44, 1),        // inside it
            extent(40, 3),        // around it
            extent(45, 1),        // not aligned
            extent(48, 0),        // below the smallest
            extent(0, 4),         // below the roots
            extent(72, 3),        // above them
            extent(64, 4),        // larger than its root
            extent(32, 64),       // no order at all
            extent(64, u32::MAX), // nor this
            extent(u64::MAX, 1),
        ] {
            assert_eq!(tree.plan_at(wrong), Err(NotFree), "{wrong:?}");
        }
        assert_eq!(tree.plan_at(extent(64, 3)), Ok(Step::Take(extent(64, 3))));
        assert_eq!(tree.cheapest(0), Err(TakeError::Order));
        assert_eq!(tree.cheapest(6), Err(TakeError::Exhausted));
        tree.release(block).unwrap();
        assert_eq!(tree.cheapest(5), Ok((extent(32, 5), 3)));
    }

    #[test]
    fn placement_is_all_or_nothing() {
        let place = |orders: &[u32], words: usize| {
            let mut memory = std::vec![8; words];
            let mut at = std::vec![None; orders.len()];
            BlockTree::<()>::place(&mut memory, 0, &[extent(8, 3)], orders, |i, block| {
                at[i] = Some(block.extent());
            })
            .map(|mut tree| tree.take(0).map(|b| b.extent()))
            .map(|next| (next, at))
        };
        // In the order given, these would not fit.
        let (next, at) = place(&[0, 1, 2], 31).unwrap();
        assert_eq!(at, [extent(14, 0), extent(12, 1), extent(8, 2)].map(Some));
        assert_eq!(next, Ok(extent(15, 0)));
        let (next, _) = place(&[0, 1, 2, 0], 33).unwrap();
        assert_eq!(next, Err(TakeError::Exhausted));
        assert_eq!(place(&[], 25).unwrap().0, Ok(extent(8, 0)));
        for orders in [&[0, 1, 2, 0, 0][..], &[4], &[64], &[0, u32::MAX]] {
            assert_eq!(place(orders, 40).err(), Some(PlaceError::Demands));
        }
        assert_eq!(
            place(&[0, 1, 2], 30).err(),
            Some(PlaceError::Start(StartError::Memory(31)))
        );
    }

    /// Rebuilds over one root of 32 bytes and one of 8, and says what was given back.
    fn rebuilt(memory: &mut Vec<u64>, leaves: &[Leaf]) -> Result<Vec<Extent>, RebuildError> {
        let roots = [extent(0, 5), extent(32, 3)];
        memory.clear();
        memory.resize(BlockTree::<()>::words(1, &roots).unwrap(), 0xdead_beef);
        let mut given = Vec::new();
        let result = BlockTree::<()>::from_blocks(memory, 1, &roots, leaves, |i, block| {
            assert!(leaves[i].is_held());
            assert_eq!(leaves[i].extent(), block.extent());
            given.push(block.extent());
        });
        if let Err(why) = result {
            assert!(given.is_empty(), "nothing is given after a refusal");
            return Err(why);
        }
        Ok(given)
    }

    #[test]
    fn a_tree_is_made_again_from_its_blocks_in_any_order() {
        let mut memory = Vec::new();
        let mut tree = started(&mut memory, 1, &[extent(0, 5), extent(32, 3)]);
        let blocks = [4, 3, 1, 1, 2].map(|order| tree.take(order).unwrap());
        let extents = blocks.each_ref().map(Block::extent);
        assert_eq!(extents[1], extent(32, 3));
        let [large, _, small, other, _] = blocks;
        tree.release(small).unwrap();
        tree.release(large).unwrap();
        assert!(tree.divided() > 0);
        let mut leaves = [
            Leaf::free(extents[0]),
            Leaf::held(extents[1]),
            Leaf::free(extents[2]),
            Leaf::held(other.extent()),
            Leaf::held(extents[4]),
            Leaf::free(extent(24, 3)),
        ];
        // The tree itself, without the words a call answers in.
        let expected = memory[4..].to_vec();
        for _ in 0..leaves.len() {
            leaves.rotate_left(1);
            for list in [leaves, {
                let mut l = leaves;
                l.reverse();
                l
            }] {
                let mut again = Vec::new();
                let given = rebuilt(&mut again, &list).unwrap();
                assert_eq!(given.len(), 3);
                assert_eq!(again[4..], expected);
            }
        }
    }

    #[test]
    fn a_rebuilt_tree_goes_on_as_before() {
        let mut memory = [0; 6 + 3 + 16];
        let leaves = [Leaf::held(extent(8, 2)), Leaf::free(extent(12, 2))];
        let mut held = None;
        let mut tree =
            BlockTree::<()>::from_blocks(&mut memory, 0, &[extent(8, 3)], &leaves, |_, block| {
                held = Some(block);
            })
            .unwrap();
        assert_eq!(tree.take(3).err(), Some(TakeError::Exhausted));
        assert_eq!(tree.take(2).unwrap().extent(), extent(12, 2));
        tree.release(held.unwrap()).unwrap();
        assert_eq!(tree.take(2).unwrap().extent(), extent(8, 2));
    }

    #[test]
    fn a_list_that_is_not_a_tree_is_refused() {
        let good = [
            Leaf::held(extent(0, 3)),
            Leaf::free(extent(8, 3)),
            Leaf::held(extent(16, 4)),
            Leaf::free(extent(32, 2)),
            Leaf::held(extent(36, 2)),
        ];
        let mut memory = Vec::new();
        assert!(rebuilt(&mut memory, &good).is_ok());
        assert_eq!(rebuilt(&mut memory, &[]), Err(RebuildError::Gap));
        for i in 0..good.len() {
            let mut lost = good.to_vec();
            let leaf = lost.remove(i);
            assert_eq!(rebuilt(&mut memory, &lost), Err(RebuildError::Gap), "{i}");
            let Extent { offset, order } = leaf.extent();
            for wrong in [
                extent(offset, 0),          // below the smallest
                extent(offset, order + 1),  // over its neighbour, or not aligned
                extent(offset + 1, order),  // not aligned
                extent(offset + 40, order), // outside the roots
                extent(offset | 1 << 63, order),
                extent(offset, 64),
                extent(offset, u32::MAX),
            ] {
                let mut list = good;
                list[i] = Leaf::held(wrong);
                assert_eq!(
                    rebuilt(&mut memory, &list),
                    Err(RebuildError::Misfit),
                    "{list:?}"
                );
            }
            for double in [Leaf::held(leaf.extent()), Leaf::free(leaf.extent())] {
                let mut list = good.to_vec();
                list.push(double);
                assert_eq!(rebuilt(&mut memory, &list), Err(RebuildError::Misfit));
            }
        }
        let start = |words, min| {
            BlockTree::<()>::from_blocks(
                &mut std::vec![0; words],
                min,
                &[extent(8, 3)],
                &[],
                |_, _| (),
            )
            .err()
        };
        assert_eq!(
            start(24, 0),
            Some(RebuildError::Start(StartError::Memory(25)))
        );
        assert_eq!(start(99, 4), Some(RebuildError::Start(StartError::Config)));
    }
}
