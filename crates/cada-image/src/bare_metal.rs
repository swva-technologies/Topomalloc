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

use crate::replay::{replay, Failure, Linked, Maker, Subject, Written, WORDS};

/// Calls in one measurement.
const CALLS: u64 = 1000;

/// The shape of the measured pool: three summary levels are in use.
const CAPACITY: u32 = 8192;
/// Slots in a measured batch.
const BATCH: u32 = 32;

/// The most instructions a call may cost above the same call written in Rust.
const BUDGET: u64 = 16;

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
    let passed = match check(memory, &mut out) {
        Ok(passed) => passed,
        Err(failure) => {
            let _ = writeln!(out, "pool: {failure:?}");
            false
        }
    };
    stop(u64::from(!passed))
}

/// Replays the vectors, then compares costs. False if a call is over budget.
fn check(memory: &mut [u64], out: &mut Console) -> Result<bool, Failure> {
    let calls = replay::<Linked>(memory)?;
    replay::<Written>(memory)?;
    let _ = writeln!(out, "pool: {calls} calls agree with the specification");
    let linked = measure::<Linked>(memory).ok_or(Failure::Differs(calls))?;
    let written = measure::<Written>(memory).ok_or(Failure::Differs(calls))?;
    let _ = writeln!(
        out,
        "pool: instructions a call, compiled from Lean / written in Rust"
    );
    let mut passed = true;
    for ((name, lean), (_, rust)) in linked.iter().zip(&written) {
        let _ = writeln!(out, "pool: {name}: {} / {}", Tenths(*lean), Tenths(*rust));
        // A count of 0 means that nothing was counted.
        passed &= *rust != 0 && *lean <= rust + BUDGET * CALLS;
    }
    if !passed {
        let _ = writeln!(out, "pool: over budget, or nothing was counted");
    }
    Ok(passed)
}

/// Instructions of [`CALLS`] calls of each kind.
type Costs = [(&'static str, u64); 5];

/// Measures each call on a pool with its low half taken, so that a take passes
/// through every level of the index.
fn measure<M: Maker>(memory: &mut [u64]) -> Option<Costs> {
    let mut pool = M::start(memory, CAPACITY, BATCH)?;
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
    if !good || given != CALLS / 10 * u64::from(BATCH) {
        return None;
    }
    Some([
        ("take", take.saturating_sub(empty)),
        ("resolve", resolve.saturating_sub(empty)),
        ("release", release.saturating_sub(empty)),
        ("release, refused as stale", stale.saturating_sub(empty)),
        ("take_many, for 32 slots", many),
    ])
}

/// Instructions that `f` takes over all the handles, with the loop's own.
#[inline(never)]
fn count(handles: &mut [u64], mut f: impl FnMut(&mut u64)) -> u64 {
    let start = retired();
    for handle in handles {
        f(handle);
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
