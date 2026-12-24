// SPDX-License-Identifier: MIT
//! Test program for the linked cores. It is never part of a product.
//!
//! It replays the answers of the pool's specification against the compiled core,
//! on the host and as a bare-metal AArch64 program. The bare-metal form also
//! counts the instructions of each call, beside the same operations written in
//! Rust, and fails if the core is over its budget. `cargo xtask image` runs it.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod bare_metal;
mod direct;
mod replay;

#[cfg(not(target_os = "none"))]
fn main() -> Result<(), replay::Failure> {
    let mut memory = vec![0; replay::WORDS];
    let calls = replay::replay::<replay::Linked>(&mut memory)?;
    replay::replay::<replay::Written>(&mut memory)?;
    println!("pool: {calls} calls agree with the specification");
    Ok(())
}
