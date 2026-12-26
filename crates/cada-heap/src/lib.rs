// SPDX-License-Identifier: MIT
//! A heap over a fixed region, for setup and control work, in memory the caller
//! supplies.
//!
//! The heap is Lean code (`Cada.Core.Heap`), compiled and linked by `build.rs`.
//! `Cada.Refinement.Heap` proves that every call does what `Cada.Spec.Heap` says: live
//! allocations never overlap, each is large enough and aligned, a free takes only the
//! start of a live one, and a request inside its budget is never refused. This crate
//! decides nothing. It passes words to the core and gives its answers types.
//!
//! The heap deals in offsets and never touches the region it describes. It is a value
//! that its owner passes by reference, not a `GlobalAlloc`.
//!
//! Sizes up to 4096 bytes go up in steps of 8. Each step is a class, served from slabs
//! of equal slots; a slab is a block of the region. Larger requests take whole blocks.
//!
//! ```
//! use cada_heap::{Class, Config, Heap};
//! use cada_tree::Extent;
//!
//! const CONFIG: Config<'_> = Config {
//!     roots: &[Extent { offset: 0, order: 20 }], // one region of 1 MiB
//!     page_order: 12,
//!     align_order: 20, // it is mapped at a multiple of 1 MiB
//! };
//! // Every slab is 4 KiB, and 100 objects of 64 bytes can always be had.
//! let class = |size| Class { slab_order: 12, budget: if size == 64 { 100 } else { 0 } };
//!
//! const WORDS: usize = CONFIG.words().unwrap(); // sizes are constants
//! let mut memory = vec![0; WORDS];
//! let mut heap = Heap::start(&mut memory, &CONFIG, class).unwrap();
//! let object = heap.alloc(61, 8).unwrap();
//! assert_eq!((object.offset % 8, object.size), (0, 64));
//! assert_eq!(heap.usable_size(object.offset), Some(64));
//! heap.free(object.offset).unwrap();
//! assert!(heap.free(object.offset).is_err());
//! ```

#![no_std]
#![deny(missing_docs)]

use core::fmt;

use cada_tree::{BlockTree, Extent, StartError as TreeError};

/// The linked core, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// The status word of a call that did what was asked.
const DONE: u64 = 0;
/// The status of an alignment the heap does not grant.
const BAD_ALIGN: u64 = 2;
/// The status of a start that needs more memory.
const TOO_LITTLE: u64 = 6;
/// The status of a start whose budgets do not fit.
const NO_ROOM: u64 = 7;

/// Small sizes go up in steps of this many bytes.
const STEP: usize = 8;
/// How many small classes there are.
const CLASSES: usize = 512;
/// The words of a class and of a page.
const RECORD: usize = 5;
/// The words between the tree's and the pages': the alignment and the classes.
const HEAD: usize = 1 + CLASSES * RECORD;

/// The region of a heap, fixed at start.
#[derive(Clone, Copy, Debug)]
pub struct Config<'a> {
    /// The ranges of offsets the heap gives out, in order of offset.
    pub roots: &'a [Extent],
    /// The base-2 logarithm of a page, the smallest block: 9 or more.
    pub page_order: u32,
    /// Offset 0 is at an address that is a multiple of 2 to this power, at most 63. No
    /// larger alignment is granted.
    pub align_order: u32,
}

impl Config<'_> {
    /// How many words of memory the heap needs. `None` if the region is over the
    /// limits; see [`StartError::Config`].
    ///
    /// This is a constant, so that it can be the length of an array. The core works out for
    /// itself whether the memory is enough, and does not rely on this.
    #[must_use]
    pub const fn words(&self) -> Option<usize> {
        let Some(tree) = self.tree_words() else {
            return None;
        };
        if self.page_order < 9 {
            return None;
        }
        // A page has a bit for each of the 8-byte slots it can hold.
        let Some(slots) = 1_usize.checked_shl(self.page_order - 9) else {
            return None;
        };
        let Some(page) = slots.checked_add(RECORD) else {
            return None;
        };
        // Page numbers go up to half the words of the tree.
        let Some(pages) = (tree / 2).checked_mul(page) else {
            return None;
        };
        let Some(rest) = pages.checked_add(HEAD) else {
            return None;
        };
        rest.checked_add(tree)
    }

    const fn tree_words(&self) -> Option<usize> {
        BlockTree::<()>::words(self.page_order, self.roots)
    }
}

/// How the heap serves the small requests of one size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Class {
    /// The base-2 logarithm of a slab: at least a page, with room for 1 to 65,536 slots.
    pub slab_order: u32,
    /// How many objects of this size can always be had. The slabs for them are taken
    /// at start and never given back.
    pub budget: u64,
}

/// A live allocation. It is only a description: holding one gives no right to the bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Span {
    /// Where it starts.
    pub offset: u64,
    /// How many bytes can be used, at least as many as were asked for.
    pub size: u64,
}

/// Why a heap did not start.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StartError {
    /// The configuration is not valid. The region must be one that a [`BlockTree`]
    /// accepts, with pages of at least 512 bytes, and an alignment order of at most 63.
    /// Each class needs a slab of at least a page, with 1 to 65,536 slots.
    Config,
    /// The memory is smaller than this many words.
    Memory(usize),
    /// The region has no room for the slabs that the budgets need.
    Budgets,
}

/// Why an allocation was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AllocError {
    /// The alignment is not a power of two, or is larger than the region's.
    Align,
    /// There is no room.
    Exhausted,
}

/// No live allocation starts at this offset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NotLive;

/// A heap.
pub struct Heap<'a> {
    /// What the core left behind: always a well-formed heap.
    memory: &'a mut [u64],
}

impl<'a> Heap<'a> {
    /// Starts an empty heap. `class` says how to serve each small size: it is called
    /// with 8, 16 and so on to 4096. What the memory held does not matter.
    pub fn start(
        memory: &'a mut [u64],
        config: &Config,
        mut class: impl FnMut(usize) -> Class,
    ) -> Result<Self, StartError> {
        let words = config.words().ok_or(StartError::Config)?;
        let at = config.tree_words().ok_or(StartError::Config)?;
        let memory = memory.get_mut(..words).ok_or(StartError::Memory(words))?;
        BlockTree::<()>::start(memory, config.page_order, config.roots).map_err(
            |why| match why {
                TreeError::Config => StartError::Config,
                TreeError::Memory(words) => StartError::Memory(words),
            },
        )?;
        let classes = memory.get_mut(at + 1..at + HEAD).unwrap_or_default();
        for (c, record) in classes.chunks_exact_mut(RECORD).enumerate() {
            let class = class((c + 1) * STEP);
            if let [order, _, budget, _, _] = record {
                *order = class.slab_order.into();
                *budget = class.budget;
            }
        }
        // SAFETY: `memory` is ours alone for `'a` and has exactly the length given
        // here. The call above left a block tree in it that is just started, and only
        // words after the tree were written since. That is all `Fresh` asks; the core
        // checks the rest.
        unsafe {
            linked::cada_heap_start(
                config.align_order.into(),
                memory.len() as u64,
                memory.as_mut_ptr(),
            );
        }
        let heap = Self { memory };
        match heap.word(0) {
            DONE => Ok(heap),
            TOO_LITTLE => Err(StartError::Memory(words)),
            NO_ROOM => Err(StartError::Budgets),
            _ => Err(StartError::Config),
        }
    }

    /// Allocates at least `size` bytes at a multiple of `align`, a power of two. A size
    /// of 0 counts as 1. A refusal changes nothing.
    ///
    /// The usable size of a small allocation is its size rounded up to a multiple of 8
    /// and of `align`.
    pub fn alloc(&mut self, size: u64, align: u64) -> Result<Span, AllocError> {
        // SAFETY: `memory` holds a well-formed heap: `start` made one, every call of the
        // core leaves one (`Cada.Core.Heap.Heap.wf`), and nothing else writes to it. It
        // is borrowed mutably for the call.
        unsafe { linked::cada_heap_alloc(self.memory.as_mut_ptr(), size, align) };
        match self.word(0) {
            DONE => Ok(Span {
                offset: self.word(2),
                size: self.word(3),
            }),
            BAD_ALIGN => Err(AllocError::Align),
            _ => Err(AllocError::Exhausted),
        }
    }

    /// Frees the allocation that starts at this offset. A refusal changes nothing.
    pub fn free(&mut self, offset: u64) -> Result<(), NotLive> {
        // SAFETY: as in `alloc`.
        unsafe { linked::cada_heap_free(self.memory.as_mut_ptr(), offset) };
        if self.word(0) == DONE {
            Ok(())
        } else {
            Err(NotLive)
        }
    }

    /// The usable size of the allocation that starts at this offset, if there is one.
    pub fn usable_size(&mut self, offset: u64) -> Option<u64> {
        // SAFETY: as in `alloc`.
        unsafe { linked::cada_heap_usable_size(self.memory.as_mut_ptr(), offset) };
        (self.word(0) == DONE).then(|| self.word(3))
    }

    /// A word of the heap. Every heap has more than the four the core answers in.
    fn word(&self, i: usize) -> u64 {
        self.memory.get(i).copied().unwrap_or(u64::MAX)
    }
}

impl fmt::Debug for Heap<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Heap")
            .field("page_order", &self.word(4))
            .field("roots", &self.word(5))
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use std::vec::Vec;

    const PAGE: Class = Class {
        slab_order: 12,
        budget: 0,
    };

    fn region(roots: &[Extent]) -> Config<'_> {
        Config {
            roots,
            page_order: 12,
            align_order: 21,
        }
    }

    fn started<'a>(
        memory: &'a mut Vec<u64>,
        config: &Config,
        class: impl FnMut(usize) -> Class,
    ) -> Result<Heap<'a>, StartError> {
        memory.resize(config.words().unwrap(), 0xdead_beef);
        Heap::start(memory, config, class)
    }

    const ROOT: Extent = Extent {
        offset: 1 << 20,
        order: 16,
    };

    #[test]
    fn only_possible_heaps_start() {
        let start = |config: Config, class: Class| {
            let mut memory = std::vec![7; 100_000];
            Heap::start(&mut memory, &config, |_| class).err()
        };
        let bad = Some(StartError::Config);
        let class = |slab_order, budget| Class { slab_order, budget };
        assert_eq!(start(region(&[ROOT]), PAGE), None);
        assert_eq!(start(region(&[]), PAGE), None);
        assert_eq!(start(region(&[]), class(12, 1)), Some(StartError::Budgets));
        // A slab under a page, over 65,536 slots, and of an impossible order.
        for order in [11, 20, 63, 64, u32::MAX] {
            assert_eq!(start(region(&[ROOT]), class(order, 0)), bad, "{order}");
        }
        assert_eq!(start(region(&[ROOT, ROOT]), PAGE), bad);
        for (page_order, align_order) in [(12, 64), (8, 20), (17, 20)] {
            let config = Config {
                roots: &[ROOT],
                page_order,
                align_order,
            };
            assert_eq!(start(config, class(18, 0)), bad);
        }
    }

    #[test]
    fn little_memory_is_refused_and_nothing_past_the_end_is_touched() {
        let config = region(&[ROOT]);
        let words = config.words().unwrap();
        assert_eq!(words, 41 + 2561 + 20 * (5 + 8));
        for words_given in [0, 5, 40, 41, words - 1] {
            let mut memory = std::vec![0; words_given];
            assert_eq!(
                Heap::start(&mut memory, &config, |_| PAGE).err(),
                Some(StartError::Memory(words))
            );
        }
        let mut memory = std::vec![9; words + 2];
        let mut heap = Heap::start(&mut memory, &config, |_| PAGE).unwrap();
        while heap.alloc(8, 8).is_ok() {}
        assert_eq!(memory[words..], [9, 9]);
    }

    #[test]
    fn sizes_and_alignments_are_as_promised() {
        let mut memory = Vec::new();
        let mut heap = started(&mut memory, &region(&[ROOT]), |_| PAGE).unwrap();
        for (size, align, usable) in [
            (0, 1, 8),
            (1, 1, 8),
            (8, 8, 8),
            (9, 8, 16),
            (24, 16, 32),
            (100, 64, 128),
            (4096, 1, 4096),
            (1, 4096, 4096),
            (4097, 1, 8192),
            (5000, 1 << 13, 8192),
            (1, 1 << 14, 1 << 14),
        ] {
            let span = heap.alloc(size, align).unwrap();
            assert_eq!(span.size, usable, "{size} at {align}");
            assert_eq!(span.offset % align, 0);
            assert_eq!(heap.usable_size(span.offset), Some(usable));
            assert_eq!(heap.usable_size(span.offset + 1), None);
            assert_eq!(heap.free(span.offset + 1), Err(NotLive));
            assert_eq!(heap.free(span.offset), Ok(()));
            assert_eq!(heap.free(span.offset), Err(NotLive));
        }
        for align in [0, 3, 12, 1 << 22, u64::MAX] {
            assert_eq!(heap.alloc(8, align), Err(AllocError::Align));
        }
        for size in [(1 << 16) + 1, u64::MAX] {
            assert_eq!(heap.alloc(size, 1), Err(AllocError::Exhausted));
        }
        // Everything was given back.
        assert_eq!(heap.alloc(1 << 16, 1).map(|s| s.offset), Ok(ROOT.offset));
        for offset in [0, ROOT.offset - 1, ROOT.offset + 8, u64::MAX] {
            assert_eq!(heap.free(offset), Err(NotLive));
        }
    }

    #[test]
    fn a_budget_is_kept_whatever_else_is_allocated() {
        let mut memory = Vec::new();
        let class = |size| Class {
            slab_order: 12,
            budget: if size == 64 { 65 } else { 0 },
        };
        let mut heap = started(&mut memory, &region(&[ROOT]), class).unwrap();
        while heap.alloc(4096, 8).is_ok() {}
        for round in 0..2 {
            // Two slabs of 64 slots were reserved for 65 objects.
            let held: Vec<u64> = (0..128)
                .map(|_| heap.alloc(64, 8).unwrap().offset)
                .collect();
            assert_eq!(heap.alloc(64, 8), Err(AllocError::Exhausted), "{round}");
            for offset in held {
                heap.free(offset).unwrap();
            }
        }
    }

    #[test]
    fn budgets_that_do_not_fit_are_refused() {
        let mut memory = Vec::new();
        let fits = |pages| {
            let class = |size| Class {
                slab_order: 12,
                budget: if size == 4096 { pages } else { 0 },
            };
            started(&mut memory, &region(&[ROOT]), class).map(|_| ())
        };
        assert_eq!(
            [16, 17, u64::MAX].map(fits),
            [Ok(()), Err(StartError::Budgets), Err(StartError::Budgets)]
        );
    }
}
