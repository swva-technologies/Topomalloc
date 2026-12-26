// SPDX-License-Identifier: MIT
//! The bare-metal form: entry, console, exit and instruction counting.
//!
//! It runs alone at EL1 with the MMU off, on a machine with semihosting. Its
//! counts are exact when QEMU runs with `-icount`.

#![allow(unsafe_code)]

use core::arch::{asm, global_asm};
use core::fmt::{self, Write};
use core::hint::black_box;
use core::panic::PanicInfo;

use cada_heap::{Class, Config, Span};
use cada_pool::Handle;
use cada_tree::{Extent, Leaf, Step};

use crate::vectors::Failure;
use crate::{heap, pool, tree};

/// Calls in one measurement.
const CALLS: u64 = 1000;

/// The shape of the measured pool: three summary levels are in use.
const CAPACITY: u32 = 8192;
/// Slots in a measured batch.
const BATCH: u32 = 32;

/// The roots of the measured tree, 4 GiB in all.
const ROOTS: [Extent; 4] = [root(1), root(2), root(3), root(4)];
/// The measured tree's smallest block, 64 KiB: 14 levels below a root.
const SMALLEST: u32 = 16;

/// The region of the measured heap: 16 MiB in pages of 4 KiB.
const REGION: Config<'_> = Config {
    roots: &[Extent {
        offset: 0,
        order: 24,
    }],
    page_order: 12,
    align_order: 24,
};

/// The most instructions a call may cost above the same call written in Rust.
const BUDGET: u64 = 16;
/// The same for the region heap, which serves setup and control work only. Each of its
/// calls finds the heap's words behind the tree's again, and answers in memory.
const HEAP_BUDGET: u64 = 48;

/// The same for a walk over a tree: for a call that finds a merge, or for one free
/// block that is passed.
const WALK_BUDGET: u64 = 32;

/// Words for any measured allocator, and for the replays.
const WORDS: usize = 6 + 3 * 4 + 4 * (2 << 14);
const _: () = assert!(
    WORDS >= pool::replay::WORDS && WORDS >= tree::replay::WORDS && WORDS >= heap::replay::WORDS
);

/// The root of 1 GiB at this many GiB.
const fn root(at: u64) -> Extent {
    Extent {
        offset: at << 30,
        order: 30,
    }
}

global_asm!(
    ".section .text.entry, \"ax\"",
    ".global entry",
    "entry:",
    "adrp x9, stack_top",
    "add x9, x9, :lo12:stack_top",
    "mov sp, x9",
    "bl {run}",
    run = sym run,
);

/// Memory for one pool at a time.
struct Arena(core::cell::UnsafeCell<[u64; WORDS]>);

// SAFETY: the program has one thread.
unsafe impl Sync for Arena {}

static ARENA: Arena = Arena(core::cell::UnsafeCell::new([0; WORDS]));

/// Replays, measures and stops the machine with the result.
extern "C" fn run() -> ! {
    // SAFETY: `run` is entered once and makes the only reference to the arena.
    let memory = unsafe { &mut *ARENA.0.get() };
    let mut out = Console;
    let pool = report("pool", POOL_BUDGETS, &mut out, || {
        let calls = pool::replay::replay::<pool::replay::Linked>(memory)?;
        pool::replay::replay::<pool::replay::Written>(memory)?;
        let costs = [
            measure_pool::<pool::replay::Linked>(memory),
            measure_pool::<pool::replay::Written>(memory),
        ];
        Ok((calls, costs))
    });
    let tree = report("block tree", TREE_BUDGETS, &mut out, || {
        let calls = tree::replay::replay::<tree::replay::Linked>(memory)?;
        tree::replay::replay::<tree::replay::Written>(memory)?;
        let costs = [
            measure_tree::<tree::replay::Linked>(memory),
            measure_tree::<tree::replay::Written>(memory),
        ];
        Ok((calls, costs))
    });
    let heap = report("region heap", [HEAP_BUDGET; 8], &mut out, || {
        let calls = heap::replay::replay::<heap::replay::Linked>(memory)?;
        heap::replay::replay::<heap::replay::Written>(memory)?;
        let costs = [
            measure_heap::<heap::replay::Linked>(memory),
            measure_heap::<heap::replay::Written>(memory),
        ];
        Ok((calls, costs))
    });
    stop(u64::from(!(pool && tree && heap)))
}

/// The budgets of the pool's rows. A row that finds all slots in use makes one call for each
/// and one more.
const POOL_BUDGETS: [u64; 21] = {
    let mut budgets = [BUDGET; 21];
    budgets[13] = 2 * BUDGET;
    budgets[14] = 65 * BUDGET;
    budgets[15] = 4097 * BUDGET;
    budgets
};

/// The budgets of the block tree's rows. `plan_merge` and the rows for each block pass
/// over a tree node by node. That loop costs the core more than Rust, and its calls are made
/// when a domain is created or when nothing else is to do.
const TREE_BUDGETS: [u64; 22] = {
    let mut budgets = [BUDGET; 22];
    budgets[8] = WALK_BUDGET;
    budgets[10] = WALK_BUDGET;
    budgets[12] = WALK_BUDGET;
    budgets[13] = WALK_BUDGET;
    budgets[17] = WALK_BUDGET;
    // Three divided blocks and the next region's top, so four turns of the loop.
    budgets[18] = 4 * WALK_BUDGET;
    budgets
};

/// A name for each kind of call, and the instructions of [`CALLS`] of them.
type Costs<const N: usize> = [(&'static str, u64); N];

/// Replays and measures one core, and prints what came of it. False if a call
/// answered wrongly or is over budget. The first costs are the core's.
fn report<const N: usize>(
    core: &str,
    budgets: [u64; N],
    out: &mut Console,
    run: impl FnOnce() -> Result<(usize, [Option<Costs<N>>; 2]), Failure>,
) -> bool {
    let (calls, costs) = match run() {
        Ok(done) => done,
        Err(failure) => {
            let _ = writeln!(out, "{core}: {failure:?}");
            return false;
        }
    };
    let _ = writeln!(out, "{core}: {calls} calls agree with the specification");
    let [Some(linked), Some(written)] = costs else {
        let _ = writeln!(out, "{core}: a measured call answered wrongly");
        return false;
    };
    let _ = writeln!(
        out,
        "{core}: instructions a call, compiled from Lean / written in Rust"
    );
    let mut passed = true;
    for (((name, lean), (_, rust)), budget) in linked.iter().zip(&written).zip(budgets) {
        let _ = writeln!(out, "{core}: {name}: {} / {}", Tenths(*lean), Tenths(*rust));
        // A count of 0 means that nothing was counted.
        passed &= *rust != 0 && *lean <= rust + budget * CALLS;
    }
    if !passed {
        let _ = writeln!(out, "{core}: over budget, or nothing was counted");
    }
    passed
}

/// Measures each call on a pool with its low half taken, so that a take passes
/// through every level of the index.
fn measure_pool<M: pool::replay::Maker>(memory: &mut [u64]) -> Option<Costs<21>> {
    use pool::replay::Subject;
    let mut pool = M::start(memory, CAPACITY, BATCH, (0, (1 << 48) - 1), 1)?;
    for _ in 0..CAPACITY / 2 {
        pool.take()?;
    }
    let mut handles = [0; CALLS as usize];
    let empty = count(&mut handles, |h| *h = black_box(*h));
    let take = count(&mut handles, |h| *h = pool.take().unwrap_or(u64::MAX));
    let mut good = true;
    let resolve = count(&mut handles, |h| good &= pool.resolve(*h).is_some());
    let release = count(&mut handles, |h| good &= pool.release(*h).is_some());
    let stale = count(&mut handles, |h| good &= pool.release(*h).is_none());
    let mut given = 0;
    let start = retired();
    for _ in 0..CALLS / 10 {
        pool.take_many(BATCH, &mut |h| given += u64::from(h != 0))?;
    }
    let many = (retired() - start) * 10;
    // Each run is in the first group with a free slot, after those that are full. Then
    // every run is taken, and the next call passes over all groups in vain.
    let start = retired();
    for _ in 0..CALLS / 100 {
        pool.take_run(16, &mut |h| given += u64::from(h != 0))
            .ok()?;
    }
    let run = (retired() - start) * 100;
    let groups = u64::from(CAPACITY / 64);
    while pool.take_run(32, &mut |_| ()).is_ok() {}
    let start = retired();
    let none = pool.take_run(32, &mut |_| ()).is_err();
    let group = (retired() - start) * CALLS / groups;
    let start = retired();
    pool.release_all();
    let all = (retired() - start) * CALLS / u64::from(CAPACITY);
    drop(pool);
    // A pool of one middle word.
    let mut pool = M::start(memory, 4096, BATCH, (0, (1 << 48) - 1), 1)?;
    let small = count(&mut handles, |h| *h = pool.take().unwrap_or(u64::MAX));
    good &= !handles.contains(&u64::MAX);
    let mut batch = [Handle::from_raw(0); BATCH as usize];
    let mut words = batch.iter_mut();
    pool.take_many(BATCH, &mut |h| {
        if let Some(word) = words.next() {
            *word = Handle::from_raw(h);
        }
    })?;
    let start = retired();
    let back = pool.release_many(&batch);
    let back_many = (retired() - start) * CALLS;
    good &= back == BATCH as usize;
    let [close, reuse, none_used, one_used, some_used, all_used] =
        measure_two_steps(&mut pool, &mut handles)?;
    drop(pool);
    let [resolve_ticket, other_name, release_ticket, close_ticket, reuse_ticket] =
        measure_tickets(&mut M::start(memory, 4096, BATCH, (0, (1 << 48) - 1), 1)?)?;
    if !good || !none || given != CALLS / 10 * u64::from(BATCH) + CALLS / 100 * 16 {
        return None;
    }
    Some([
        ("take", take.saturating_sub(empty)),
        ("take, from 4,096 slots", small.saturating_sub(empty)),
        ("resolve", resolve.saturating_sub(empty)),
        ("release", release.saturating_sub(empty)),
        ("release, refused as stale", stale.saturating_sub(empty)),
        ("take_many, for 32 slots", many),
        ("release_many, for 32 slots", back_many),
        ("take_run, for 16 slots", run),
        ("take_run, refused, for each group of 64", group),
        ("release_all, for each slot of the pool", all),
        ("close", close.saturating_sub(empty)),
        ("reuse, after close", reuse.saturating_sub(empty)),
        ("next_used, to find all: none of 4,096", none_used),
        ("next_used, to find all: 1 of 4,096", one_used),
        ("next_used, to find all: 64 of 4,096", some_used),
        ("next_used, to find all: 4,096 of 4,096", all_used),
        ("resolve_ticket", resolve_ticket),
        ("resolve_ticket, refused for its name", other_name),
        ("release_ticket", release_ticket),
        ("close_ticket", close_ticket),
        ("reuse_ticket, after close_ticket", reuse_ticket),
    ])
}

/// Closes slots of a pool of 4,096 and lets them be used again. Then finds all slots in use,
/// with none, one, one in each group of 64, and all of them. `handles` name all that are
/// held. A function of its own, so that the code around the other measurements stays as it
/// is.
#[inline(never)]
fn measure_two_steps(
    pool: &mut impl pool::replay::Subject,
    handles: &mut [u64; CALLS as usize],
) -> Option<[u64; 6]> {
    let mut good = true;
    let close = count(handles, |h| good &= pool.close(*h).is_some());
    let reuse = count(handles, |h| good &= pool.reuse(*h).is_some());
    let none = walk(pool, 0)?;
    while pool.take().is_some() {}
    let all = walk(pool, 4096)?;
    keep(pool, |i| i % 64 == 63)?;
    let some = walk(pool, 64)?;
    keep(pool, |i| i == 4095)?;
    let one = walk(pool, 1)?;
    good.then_some([close, reuse, none, one, some, all])
}

/// Measures the calls with a ticket, on a pool with name 1. The pool's name and another are
/// read from memory, as a ticket that came from outside is.
#[inline(never)]
fn measure_tickets(pool: &mut impl pool::replay::Subject) -> Option<[u64; 5]> {
    let mut handles = [0; CALLS as usize];
    for handle in &mut handles {
        *handle = pool.take()?;
    }
    let (name, other) = (black_box(1), black_box(2));
    let empty = count(&mut handles, |h| *h = black_box(*h));
    let mut good = true;
    let resolve = count(&mut handles, |h| good &= pool.present(2, name, *h).is_ok());
    let refused = count(&mut handles, |h| {
        good &= pool.present(2, other, *h).is_err()
    });
    let release = count(&mut handles, |h| good &= pool.present(3, name, *h).is_ok());
    for handle in &mut handles {
        *handle = pool.take()?;
    }
    let close = count(&mut handles, |h| good &= pool.present(7, name, *h).is_ok());
    let reuse = count(&mut handles, |h| good &= pool.present(8, name, *h).is_ok());
    good.then(|| [resolve, refused, release, close, reuse].map(|n| n.saturating_sub(empty)))
}

/// The instructions to find every slot in use, if there are this many: one call for each
/// and one that finds no more.
#[inline(never)]
fn walk(pool: &mut impl pool::replay::Subject, used: u32) -> Option<u64> {
    let (mut from, mut found) = (0, 0);
    let start = retired();
    while let Some((_, handle)) = pool.next_used(from) {
        from = (handle & 0xffff) as u32 + 1;
        found += 1;
    }
    let cost = (retired() - start) * CALLS;
    (found == used).then_some(cost)
}

/// Gives back every held slot but these.
fn keep(pool: &mut impl pool::replay::Subject, these: impl Fn(u64) -> bool) -> Option<()> {
    let mut from = 0;
    while let Some((_, handle)) = pool.next_used(from) {
        let i = handle & 0xffff;
        from = i as u32 + 1;
        if !these(i) {
            pool.release(handle)?;
        }
    }
    Some(())
}

/// Measures how long a rebuild takes for each block of a tree of ten levels that is all in
/// smallest blocks, one in 16 free. The time to start the tree is part of it.
fn measure_rebuild<M: tree::replay::Maker>(memory: &mut [u64]) -> Option<u64> {
    const LISTED: usize = 1 << 10;
    let mut leaves = [Leaf::free(ROOTS[0]); LISTED];
    for (leaf, i) in leaves.iter_mut().zip(0..) {
        let extent = Extent {
            offset: i << SMALLEST,
            order: SMALLEST,
        };
        *leaf = if i % 16 == 0 {
            Leaf::free(extent)
        } else {
            Leaf::held(extent)
        };
    }
    let root = Extent {
        offset: 0,
        order: SMALLEST + 10,
    };
    let start = retired();
    let tree = M::rebuild(memory, SMALLEST, &[root], black_box(&leaves));
    let cost = retired() - start;
    tree.is_ok().then_some(cost * CALLS / LISTED as u64)
}

/// Measures the search for the cheapest block, and the steps towards a chosen one, on a tree
/// of ten levels that is all in free smallest blocks.
fn measure_cheapest<M: tree::replay::Maker>(memory: &mut [u64]) -> Option<[u64; 4]> {
    use tree::replay::Subject;
    const LEVELS: u32 = 10;
    let root = Extent {
        offset: 0,
        order: SMALLEST + LEVELS,
    };
    let mut leaves = [Leaf::free(root); 1 << LEVELS];
    for (leaf, i) in leaves.iter_mut().zip(0..) {
        *leaf = Leaf::free(Extent {
            offset: i << SMALLEST,
            order: SMALLEST,
        });
    }
    let mut tree = M::rebuild(memory, SMALLEST, &[root], &leaves).ok()?;
    let mut answers = [None; 2];
    let start = retired();
    answers[0] = tree.cheapest(root.order).ok();
    let merges = retired() - start;
    let start = retired();
    answers[1] = tree.cheapest(SMALLEST + 2).ok();
    let regions = retired() - start;
    let first = Extent {
        order: SMALLEST + 2,
        ..root
    };
    let all = (1 << LEVELS) - 1;
    if answers != [Some((root, all)), Some((first, 3))] {
        return None;
    }
    let mut good = true;
    let mut last = [Extent {
        offset: (1 << (SMALLEST + LEVELS)) - (1 << (SMALLEST + 1)),
        order: SMALLEST + 1,
    }; CALLS as usize];
    let empty = count(&mut last, |b| *b = black_box(*b));
    let at_merge = count(&mut last, |b| {
        good &= tree.plan_at(*b) == Ok(Step::Merge(*b));
    });
    good &= tree.commit(Step::Merge(last[0])).is_ok();
    let at_split = count(&mut last, |b| {
        let half = Extent {
            order: SMALLEST,
            ..*b
        };
        good &= tree.plan_at(half) == Ok(Step::Split(*b));
    });
    good.then_some([
        merges * CALLS / all,
        regions * CALLS / (1 << (LEVELS - 2)),
        at_merge.saturating_sub(empty),
        at_split.saturating_sub(empty),
    ])
}

/// Measures each call on a tree with half of its first root taken in smallest
/// blocks, so that the walks go to the bottom.
fn measure_tree<M: tree::replay::Maker>(memory: &mut [u64]) -> Option<Costs<22>> {
    use tree::replay::Subject;
    const NONE: Extent = Extent {
        offset: 0,
        order: 0,
    };
    let mut tree = M::place(memory, SMALLEST, &ROOTS, &[], &mut [])?;
    for _ in 0..1 << 13 {
        tree.take(SMALLEST).ok()?;
    }
    // The other roots go too, so that a large block needs a merge in the first.
    for _ in 1..ROOTS.len() {
        tree.take(30).ok()?;
    }
    let mut good = true;
    let mut blocks = [NONE; CALLS as usize];
    let empty = count(&mut blocks, |b| *b = black_box(*b));
    let divide = count(&mut blocks, |b| {
        *b = tree.take(SMALLEST).unwrap_or(NONE);
    });
    let mut release = |tree: &mut M::Tree<'_>, blocks: &[Extent; CALLS as usize]| {
        let mut held = blocks.map(M::Tree::hold);
        count(&mut held, |b| {
            good &= b.take().is_some_and(|b| tree.release(b).is_ok());
        })
    };
    let released = release(&mut tree, &blocks);
    let mut planned = true;
    let plan = count(&mut blocks, |_| {
        planned &= matches!(tree.plan(SMALLEST), Ok(Step::Take(_)));
    });
    let cheapest = count(&mut blocks, |b| {
        planned &= matches!(tree.cheapest(SMALLEST), Ok((_, 0)));
        *b = black_box(*b);
    });
    let mut taken = true;
    let commit = count(&mut blocks, |b| {
        taken &= tree.commit(Step::Take(*b)).is_ok();
    });
    release(&mut tree, &blocks);
    let take = count(&mut blocks, |b| {
        taken &= tree.take(SMALLEST) == Ok(*b);
    });
    release(&mut tree, &blocks);
    // The free blocks lie side by side, so they make half as many pairs.
    let mut pairs = blocks;
    for (pair, i) in pairs.iter_mut().zip(0..) {
        *pair = Extent {
            offset: blocks[0].offset + (i << (SMALLEST + 1)),
            order: SMALLEST + 1,
        };
    }
    let (pairs, _) = pairs.split_at_mut(CALLS as usize / 2);
    let plan_merge = count(pairs, |_| {
        planned &= matches!(tree.plan(29), Ok(Step::Merge(_)))
    });
    let merge = count(pairs, |b| taken &= tree.commit(Step::Merge(*b)).is_ok());
    let split = count(pairs, |b| taken &= tree.commit(Step::Split(*b)).is_ok());
    let idle_merge = count(pairs, |_| {
        planned &= matches!(tree.plan_merge(), Some(Step::Merge(_)));
    });
    let mut wanted = [0; 64];
    for order in [SMALLEST, SMALLEST + 2, SMALLEST + 4] {
        wanted[order as usize] = 2;
    }
    let fits = count(pairs, |_| good &= tree.fits(&wanted).is_ok());
    // One take makes every merge of the free half.
    let divided = tree.divided();
    let start = retired();
    let half = tree.take(29).ok()?;
    let merging = retired() - start;
    let merged_each = merging * CALLS / divided.checked_sub(tree.divided()).filter(|&n| n > 0)?;
    good &= tree.release(M::Tree::hold(half)?).is_ok();
    // Every merge is made, so that what is free is in few blocks.
    while let Some(step) = tree.plan_merge() {
        taken &= tree.commit(step).is_ok();
    }
    let mut needed = Ok(0);
    let splits = count(pairs, |_| needed = tree.splits(&wanted));
    good &= needed.is_ok();
    // Every second block of those taken first goes back, so nothing merges and the count
    // of small blocks passes each one.
    let mut freed = 0;
    for i in (0..1 << 13).step_by(2) {
        let extent = Extent {
            offset: ROOTS[0].offset + (i << SMALLEST),
            order: SMALLEST,
        };
        good &= tree.release(M::Tree::hold(extent)?).is_ok();
        freed += 1;
    }
    let mut wanted = [0; 64];
    wanted[SMALLEST as usize] = freed;
    let start = retired();
    good &= tree.fits(&wanted).is_ok();
    let fits_each = (retired() - start) * CALLS / freed;
    let start = retired();
    good &= tree.splits(&wanted) == Ok(0);
    let splits_each = (retired() - start) * CALLS / freed;
    let start = retired();
    let divided = tree.divided();
    let divided_each = (retired() - start) * CALLS / divided.max(1);
    let mut most = 0;
    let most_divided = count(pairs, |_| most = tree.most_divided());
    good &= most >= divided;
    drop(tree);
    let [merges, regions, at_merge, at_split] = measure_cheapest::<M>(memory)?;
    let rebuild = measure_rebuild::<M>(memory)?;
    if !good || !planned || !taken || blocks.contains(&NONE) {
        return None;
    }
    let net = |cost: u64| cost.saturating_sub(empty);
    Some([
        ("plan", net(plan)),
        ("plan, for a merge", net(2 * plan_merge)),
        ("commit of a take", net(commit)),
        ("commit of a split", net(2 * split)),
        ("commit of a merge", net(2 * merge)),
        ("release", net(released)),
        ("take, with a block of its order free", net(take)),
        ("take, with the splits it needs", net(divide)),
        ("plan_merge", net(2 * idle_merge)),
        ("fits, for 3 orders", net(2 * fits)),
        ("fits, for each separate free block", fits_each),
        ("splits, for 3 orders", net(2 * splits)),
        ("splits, for each separate free block", splits_each),
        ("divided, for each divided block", divided_each),
        ("most_divided, for 4 roots", net(2 * most_divided)),
        ("from_blocks, for each smallest block", rebuild),
        ("cheapest, with a block of its order free", net(cheapest)),
        ("cheapest, for each merge it counts", merges),
        ("cheapest, for each region of 3 merges", regions),
        ("plan_at, for a merge", at_merge),
        ("plan_at, for a split", at_split),
        ("take, for each merge it needs", merged_each),
    ])
}

/// Measures each call on a heap whose slabs of 64-byte objects are never given back,
/// so that a small allocation finds a slab. Objects of 2048 bytes come two to a slab,
/// and each second one needs a new slab.
fn measure_heap<M: heap::replay::Maker>(memory: &mut [u64]) -> Option<Costs<8>> {
    use heap::replay::Subject;
    let class = |size| Class {
        slab_order: 12,
        budget: if size == 64 { 2 * CALLS } else { 0 },
    };
    let mut heap = M::start(memory, &REGION, class).ok()?;
    let mut spans = [Span { offset: 0, size: 0 }; CALLS as usize];
    let empty = count(&mut spans, |s| *s = black_box(*s));
    let mut good = true;
    let mut round = |size| {
        let taken = count(&mut spans, |s| match heap.alloc(size, 8) {
            Ok(span) => *s = span,
            Err(_) => good = false,
        });
        let sized = count(&mut spans, |s| {
            good &= heap.usable_size(s.offset) == Ok(s.size);
        });
        let freed = count(&mut spans, |s| good &= heap.free(s.offset).is_ok());
        let refused = count(&mut spans, |s| good &= heap.free(s.offset).is_err());
        [taken, sized, freed, refused].map(|cost| cost.saturating_sub(empty))
    };
    let [small, sized, freed, refused] = round(64);
    let [slab, _, slab_freed, _] = round(2048);
    let [large, _, large_freed, _] = round(8192);
    good.then_some([
        ("alloc of 64 bytes, with a slab", small),
        ("free of 64 bytes, its slab kept", freed),
        ("usable_size of 64 bytes", sized),
        ("free, refused", refused),
        ("alloc of 2048 bytes, half need a slab", slab),
        ("free of 2048 bytes, half end a slab", slab_freed),
        ("alloc of 8192 bytes", large),
        ("free of 8192 bytes", large_freed),
    ])
}

/// Instructions that `f` takes over all the arguments, with the loop's own.
#[inline(never)]
fn count<A>(arguments: &mut [A], mut f: impl FnMut(&mut A)) -> u64 {
    let start = retired();
    for argument in arguments {
        f(argument);
    }
    retired() - start
}

/// A total over [`CALLS`] calls, shown for one call with one decimal.
struct Tenths(u64);

impl fmt::Display for Tenths {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let tenths = self.0 * 10 / CALLS;
        write!(f, "{}.{}", tenths / 10, tenths % 10)
    }
}

/// Instructions retired so far, from performance counter 0.
fn retired() -> u64 {
    /// The architectural event "instruction architecturally executed".
    const INST_RETIRED: u64 = 8;
    let count;
    // SAFETY: the program owns the performance monitor, and these registers
    // affect no memory. Setting them again to the same values keeps the count.
    unsafe {
        asm!(
            "msr pmevtyper0_el0, {event}",
            "msr pmcntenset_el0, {one}",
            "msr pmcr_el0, {one}",
            "isb",
            "mrs {count}, pmevcntr0_el0",
            event = in(reg) INST_RETIRED,
            one = in(reg) 1_u64,
            count = lateout(reg) count,
            options(nomem, nostack, preserves_flags),
        );
    }
    count
}

/// The host's terminal, through semihosting.
struct Console;

impl Write for Console {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        /// `SYS_WRITEC`: print the byte at the given address.
        const WRITE_BYTE: u64 = 3;
        for byte in text.as_bytes() {
            semihost(WRITE_BYTE, core::ptr::from_ref(byte).cast());
        }
        Ok(())
    }
}

/// Ends the run with an exit code.
fn stop(code: u64) -> ! {
    /// `SYS_EXIT`, whose argument is a reason and a code.
    const EXIT: u64 = 0x18;
    /// `ADP_Stopped_ApplicationExit`.
    const FINISHED: u64 = 0x2_0026;
    let argument = [FINISHED, code];
    loop {
        semihost(EXIT, argument.as_ptr());
    }
}

/// Makes a semihosting call that only reads its argument.
fn semihost(operation: u64, argument: *const u64) {
    // SAFETY: both callers pass a pointer to live data of the size their
    // operation reads.
    unsafe {
        asm!(
            "hlt #0xf000",
            inout("x0") operation => _,
            in("x1") argument,
            options(nostack, readonly),
        );
    }
}

#[panic_handler]
fn panic(info: &PanicInfo<'_>) -> ! {
    let _ = writeln!(Console, "{info}");
    stop(1)
}
