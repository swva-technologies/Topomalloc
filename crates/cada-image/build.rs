// SPDX-License-Identifier: MIT
//! Makes the vectors from the specification on every build, so that they cannot
//! be older than it, and passes the linker script to the bare-metal program.

use std::env;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn main() -> Result<(), Box<dyn Error>> {
    let here = PathBuf::from(env::var("CARGO_MANIFEST_DIR")?);
    let root = here.join("../..").canonicalize()?;
    let out = PathBuf::from(env::var("OUT_DIR")?);
    let script = here.join("image.ld");
    for input in [
        root.join("lean/Cada/Spec"),
        here.join("PoolVectors.lean"),
        here.join("TreeVectors.lean"),
        here.join("HeapVectors.lean"),
        script.clone(),
    ] {
        println!("cargo::rerun-if-changed={}", input.display());
    }
    lake(
        &root,
        &[
            "build",
            "Cada.Spec.PoolTicket",
            "Cada.Spec.Rebuild",
            "Cada.Spec.Cheapest",
            "Cada.Spec.Heap",
        ],
    )?;
    for (generator, vectors) in [
        ("PoolVectors.lean", "pool.vectors"),
        ("TreeVectors.lean", "tree.vectors"),
        ("HeapVectors.lean", "heap.vectors"),
    ] {
        let generator = here.join(generator);
        let generator = generator.to_str().ok_or("the path is not UTF-8")?;
        let text = lake(&root, &["env", "lean", "--run", generator])?;
        fs::write(out.join(vectors), text)?;
    }
    if env::var("CARGO_CFG_TARGET_OS")? == "none" {
        println!("cargo::rustc-link-arg-bins=-T{}", script.display());
    }
    Ok(())
}

/// Runs Lake at the repository root and returns what it printed.
fn lake(root: &Path, arguments: &[&str]) -> Result<Vec<u8>, Box<dyn Error>> {
    let done = Command::new("lake")
        .args(arguments)
        .current_dir(root)
        .output()
        .map_err(|e| format!("lake: {e} (`cargo xtask setup` installs the Lean toolchain)"))?;
    if done.status.success() {
        return Ok(done.stdout);
    }
    let said = String::from_utf8_lossy(&done.stderr).into_owned();
    Err(format!("lake {arguments:?} failed:\n{said}").into())
}
