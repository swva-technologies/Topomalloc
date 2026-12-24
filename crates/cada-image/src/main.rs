// SPDX-License-Identifier: MIT
//! Test program for the linked cores. It is never part of a product.
//!
//! It replays the answers of each core's specification against the compiled core,
//! on the host and as a bare-metal AArch64 program. The bare-metal form also
//! counts the instructions of each call, beside the same operations written in
//! Rust, and fails if the core is over its budget. `cargo xtask image` runs it.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod bare_metal;
mod heap;
mod pool;
mod tree;
mod vectors;

#[cfg(not(target_os = "none"))]
fn main() -> Result<(), vectors::Failure> {
    let mut memory = vec![
        0;
        pool::replay::WORDS
            .max(tree::replay::WORDS)
            .max(heap::replay::WORDS)
    ];
    let calls = pool::replay::replay::<pool::replay::Linked>(&mut memory)?;
    pool::replay::replay::<pool::replay::Written>(&mut memory)?;
    println!("pool: {calls} calls agree with the specification");
    let calls = tree::replay::replay::<tree::replay::Linked>(&mut memory)?;
    tree::replay::replay::<tree::replay::Written>(&mut memory)?;
    println!("block tree: {calls} calls agree with the specification");
    let calls = heap::replay::replay::<heap::replay::Linked>(&mut memory)?;
    heap::replay::replay::<heap::replay::Written>(&mut memory)?;
    println!("region heap: {calls} calls agree with the specification");
    Ok(())
}
