// SPDX-License-Identifier: MIT
//! The region heap's operations written directly in Rust, to compare instruction
//! counts with. It uses the core's own layout and algorithm, on the block tree
//! written in Rust, is safe Rust and proves nothing. Nothing but this test program
//! may use it.

use cada_heap::{Class, Config};
use cada_tree::Extent;

use crate::tree::direct::{tag, Direct as Tree, LIVE};

/// Small sizes go up in steps of 8 bytes to this.
const LARGEST: u64 = 4096;
/// How many small classes there are, and the class of a page of a large block.
const CLASSES: usize = 512;

/// The words of a class; see `Cada.Core.HeapWords`.
const ORDER: usize = 0;
const SLOTS: usize = 1;
const RESERVED: usize = 2;
const SLABS: usize = 3;
const HEAD: usize = 4;

/// The words of a page.
const OFFSET: usize = 0;
const CLASS: usize = 1;
const USED: usize = 2;
const PREVIOUS: usize = 3;
const NEXT: usize = 4;

/// A heap in the caller's memory, like `cada_heap::Heap`.
pub(crate) struct Direct<'a> {
    tree: Tree<'a>,
    /// Where the tree's words end.
    end: usize,
    align_order: u32,
}

/// The bytes of a slot of this class.
const fn size_of(class: usize) -> u64 {
    (class as u64 + 1) * 8
}

impl<'a> Direct<'a> {
    /// Starts a heap. The configuration must be valid and the memory large enough.
    /// `None` if the budgets do not fit.
    pub(crate) fn start(
        memory: &'a mut [u64],
        config: &Config,
        class: impl Fn(usize) -> Class,
    ) -> Option<Self> {
        let nodes: usize = config
            .roots
            .iter()
            .map(|r| 2 << (r.order - config.page_order))
            .sum();
        let mut heap = Self {
            tree: Tree::start(memory, config.page_order, config.roots),
            end: 6 + 3 * config.roots.len() + nodes,
            align_order: config.align_order,
        };
        for c in 0..CLASSES {
            let Class { slab_order, budget } = class(8 * (c + 1));
            let slots = (1 << slab_order) / size_of(c);
            let at = heap.class(c);
            heap.tree.memory[at + ORDER] = slab_order.into();
            heap.tree.memory[at + SLOTS] = slots;
            heap.tree.memory[at + RESERVED] = budget.div_ceil(slots);
        }
        for order in (0..64).rev() {
            for c in 0..CLASSES {
                let at = heap.class(c);
                if heap.tree.memory[at + ORDER] != order {
                    continue;
                }
                let mut last = 0;
                for _ in 0..heap.tree.memory[at + RESERVED] {
                    last = heap.add_slab(c, last)?;
                }
            }
        }
        Some(heap)
    }

    /// Where the words of a class are.
    #[inline]
    fn class(&self, c: usize) -> usize {
        self.end + 1 + 5 * c
    }

    /// Where the words of a page are.
    #[inline]
    fn page(&self, g: usize) -> usize {
        self.end + 1 + 5 * CLASSES + 5 * g
    }

    /// Where the slot bits of a page are.
    #[inline]
    fn bits(&self, g: usize) -> usize {
        self.page(self.end / 2) + (g << (self.tree.smallest() - 9))
    }

    /// The page at this offset of a live block, and the block's order.
    #[inline]
    fn locate(&self, offset: u64) -> Option<(usize, u32)> {
        let root = self.tree.root_of(offset)?;
        let page = ((offset - root.offset) >> self.tree.smallest()) as usize;
        let node = (1 << root.level) + page;
        let level = (0..root.level).find(|&k| self.tree.memory[root.at + (node >> k)] != 0);
        let level = level.unwrap_or(root.level);
        (tag(self.tree.memory[root.at + (node >> level)]) == LIVE).then(|| {
            (
                root.at / 2 + (page >> level << level),
                level + self.tree.smallest(),
            )
        })
    }

    /// The page of an allocation, its block's order, and its slot if it is small.
    #[inline(never)]
    fn find(&self, offset: u64) -> Option<(usize, u32, Option<u64>)> {
        let (g, order) = self.locate(offset)?;
        let page = self.page(g);
        let distance = offset - self.tree.memory[page + OFFSET];
        let c = self.tree.memory[page + CLASS] as usize;
        if c >= CLASSES {
            return (distance == 0).then_some((g, order, None));
        }
        let slot = distance / size_of(c);
        let live = slot * size_of(c) == distance
            && slot < self.tree.memory[self.class(c) + SLOTS]
            && self.tree.memory[self.bits(g) + (slot / 64) as usize] >> (slot % 64) & 1 == 0;
        live.then_some((g, order, Some(slot)))
    }

    /// Takes a page out of its class's list.
    #[inline]
    fn unlink(&mut self, c: usize, g: usize) {
        let page = self.page(g);
        let previous = self.tree.memory[page + PREVIOUS] as usize;
        let next = self.tree.memory[page + NEXT] as usize;
        self.join(c, previous, next);
    }

    /// Makes `next` follow `previous`. A 0 stands for the end or the head.
    #[inline]
    fn join(&mut self, c: usize, previous: usize, next: usize) {
        let before = if previous == 0 {
            self.class(c) + HEAD
        } else {
            self.page(previous) + NEXT
        };
        self.tree.memory[before] = next as u64;
        if next != 0 {
            let after = self.page(next) + PREVIOUS;
            self.tree.memory[after] = previous as u64;
        }
    }

    /// Makes a slab after the page `previous` in its class's list.
    #[inline(never)]
    fn add_slab(&mut self, c: usize, previous: usize) -> Option<usize> {
        let class = self.class(c);
        let block = self.tree.take(self.tree.memory[class + ORDER] as u32)?;
        let g = self.name(block, c);
        let slots = self.tree.memory[class + SLOTS] as usize;
        let bits = self.bits(g);
        for (j, word) in self.tree.memory[bits..bits + slots.div_ceil(64)]
            .iter_mut()
            .enumerate()
        {
            let left = slots - 64 * j;
            *word = if left < 64 { (1 << left) - 1 } else { u64::MAX };
        }
        let page = self.page(g);
        self.tree.memory[page + USED] = 0;
        self.join(c, previous, g);
        self.join(c, g, 0);
        self.tree.memory[class + SLABS] += 1;
        Some(g)
    }

    /// Records what a block is for, and returns its page.
    #[inline]
    fn name(&mut self, block: Extent, c: usize) -> usize {
        let g = self.tree.root_of(block.offset).map_or(0, |root| {
            root.at / 2 + ((block.offset - root.offset) >> self.tree.smallest()) as usize
        });
        let page = self.page(g);
        self.tree.memory[page + OFFSET] = block.offset;
        self.tree.memory[page + CLASS] = c as u64;
        g
    }

    /// True if the heap grants this alignment.
    #[inline]
    pub(crate) fn grants(&self, align: u64) -> bool {
        align.is_power_of_two() && align >> self.align_order <= 1
    }

    /// Allocates, and returns the offset and the usable size. The heap must grant the
    /// alignment.
    #[inline(never)]
    pub(crate) fn alloc(&mut self, size: u64, align: u64) -> Option<(u64, u64)> {
        let size = size.max(1);
        if size > LARGEST || align > LARGEST {
            let order = (self.tree.smallest()..64).find(|&k| size.max(align) <= 1 << k)?;
            let block = self.tree.take(order)?;
            self.name(block, CLASSES);
            return Some((block.offset, 1 << order));
        }
        let c = (size.next_multiple_of(align.max(8)) / 8 - 1) as usize;
        let class = self.class(c);
        let g = match self.tree.memory[class + HEAD] as usize {
            0 => self.add_slab(c, 0)?,
            head => head,
        };
        let (page, bits) = (self.page(g), self.bits(g));
        let slots = self.tree.memory[class + SLOTS];
        let words = &mut self.tree.memory[bits..bits + slots.div_ceil(64) as usize];
        let (j, word) = words.iter_mut().enumerate().find(|(_, w)| **w != 0)?;
        let slot = 64 * j as u64 + u64::from(word.trailing_zeros());
        *word &= *word - 1;
        self.tree.memory[page + USED] += 1;
        if self.tree.memory[page + USED] == slots {
            self.unlink(c, g);
        }
        let offset = self.tree.memory[page + OFFSET] + slot * size_of(c);
        Some((offset, size_of(c)))
    }

    /// Frees an allocation. False if none starts there.
    #[inline(never)]
    pub(crate) fn free(&mut self, offset: u64) -> bool {
        let Some((g, order, slot)) = self.find(offset) else {
            return false;
        };
        let Some(slot) = slot else {
            return self.tree.release(Extent { offset, order });
        };
        let page = self.page(g);
        let c = self.tree.memory[page + CLASS] as usize;
        let class = self.class(c);
        let used = self.tree.memory[page + USED];
        let full = used == self.tree.memory[class + SLOTS];
        if used == 1 && self.tree.memory[class + RESERVED] < self.tree.memory[class + SLABS] {
            if !full {
                self.unlink(c, g);
            }
            self.tree.memory[class + SLABS] -= 1;
            let offset = self.tree.memory[page + OFFSET];
            return self.tree.release(Extent { offset, order });
        }
        if self.tree.memory[class + HEAD] as usize != g {
            if !full {
                self.unlink(c, g);
            }
            let head = self.tree.memory[class + HEAD] as usize;
            self.join(c, g, head);
            self.join(c, 0, g);
        }
        self.tree.memory[page + USED] = used - 1;
        let bits = self.bits(g);
        self.tree.memory[bits + (slot / 64) as usize] |= 1 << (slot % 64);
        true
    }

    /// The usable size of an allocation, if one starts there.
    #[inline(never)]
    pub(crate) fn usable_size(&self, offset: u64) -> Option<u64> {
        let (g, order, slot) = self.find(offset)?;
        Some(match slot {
            Some(_) => size_of(self.tree.memory[self.page(g) + CLASS] as usize),
            None => 1 << order,
        })
    }
}
