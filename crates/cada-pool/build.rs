// SPDX-License-Identifier: MIT
//! Compiles the proved core and links it into this crate.
//!
//! 1. Lake compiles the Lean modules in [`MODULES`] to C, checking their proofs.
//! 2. The C compiler in Lean's own toolchain compiles that C for the Rust target.
//! 3. The same toolchain's linker links the core by itself, by `alone.ld`. That
//!    fails if the core needs anything from Lean's runtime.
//!
//! [`CALLS`] is the one list of the core's calls. It gives both the Rust
//! declarations and a C assertion on each function Lean generated, so the two
//! sides cannot disagree about a type.

use std::env;
use std::error::Error;
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The Lean modules with code that runs.
const MODULES: [&str; 5] = ["Word", "Index", "IndexUpdate", "Pool", "PoolStart"];

/// One call of the core.
struct Call {
    /// The symbol its `@[export]` names, without the `cada_pool_` prefix.
    name: &'static str,
    /// The module that defines it.
    module: &'static str,
    /// Its type in Rust.
    rust: &'static str,
    /// Its type in C. Lean's `lean_object *` is the caller's memory.
    c: &'static str,
}

/// Every call of the core.
const CALLS: [Call; 6] = [
    Call {
        name: "words",
        module: "PoolStart",
        rust: "(capacity: u64, batch: u64) -> u64",
        c: "uint64_t(uint64_t, uint64_t)",
    },
    Call {
        name: "start",
        module: "PoolStart",
        rust: "(capacity: u64, batch: u64, memory: *mut u64) -> *mut u64",
        c: "lean_object *(uint64_t, uint64_t, lean_object *)",
    },
    Call {
        name: "take",
        module: "Pool",
        rust: "(pool: *mut u64) -> *mut u64",
        c: "lean_object *(lean_object *)",
    },
    Call {
        name: "take_many",
        module: "Pool",
        rust: "(pool: *mut u64, most: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "resolve",
        module: "Pool",
        rust: "(pool: *mut u64, handle: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "release_handle",
        module: "Pool",
        rust: "(pool: *mut u64, handle: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
];

fn main() {
    if let Err(e) = build() {
        eprintln!("{e}");
        std::process::exit(1);
    }
}

fn build() -> Result<(), Box<dyn Error>> {
    let here = PathBuf::from(env::var("CARGO_MANIFEST_DIR")?);
    let root = here.join("../..").canonicalize()?;
    let out = PathBuf::from(env::var("OUT_DIR")?);
    let script = here.join("alone.ld");
    println!("cargo::rerun-if-changed={}", script.display());
    for input in ["lean/Cada", "lakefile.toml", "lean-toolchain"] {
        println!("cargo::rerun-if-changed={}", root.join(input).display());
    }

    let mut lake = Command::new("lake");
    lake.arg("build").current_dir(&root);
    for module in MODULES {
        lake.arg(format!("Cada.Core.{module}:c"));
    }
    run(&mut lake)?;
    let prefix = run(Command::new("lake")
        .args(["env", "lean", "--print-prefix"])
        .current_dir(&root))?;
    let toolchain = Path::new(prefix.trim());

    let target = env::var("TARGET")?;
    let mut objects = Vec::new();
    for module in MODULES {
        objects.push(compile(&root, toolchain, &out, &target, module)?);
    }
    link_alone(toolchain, &script, &out, &objects)?;

    let archive = out.join("libcada_pool_core.a");
    if archive.exists() {
        fs::remove_file(&archive)?;
    }
    run(Command::new(toolchain.join("bin/llvm-ar"))
        .arg("rcs")
        .arg(&archive)
        .args(&objects))?;
    declare(&out)?;
    println!("cargo::rustc-link-search=native={}", out.display());
    println!("cargo::rustc-link-lib=static=cada_pool_core");
    Ok(())
}

/// Compiles one module's C, with an assertion on the type of each of its calls.
fn compile(
    root: &Path,
    toolchain: &Path,
    out: &Path,
    target: &str,
    module: &str,
) -> Result<PathBuf, Box<dyn Error>> {
    let generated = root
        .join(".lake/build/ir/Cada/Core")
        .join(module)
        .with_extension("c");
    let mut source = format!("#include \"{}\"\n", generated.display());
    for call in CALLS.iter().filter(|call| call.module == module) {
        let (name, c) = (call.name, call.c);
        source.push_str(&format!(
            "_Static_assert(__builtin_types_compatible_p(__typeof__(cada_pool_{name}), {c}), \
             \"cada_pool_{name} is not {c}\");\n"
        ));
    }
    let path = out.join(module).with_extension("c");
    fs::write(&path, source)?;
    let object = path.with_extension("o");
    run(Command::new(toolchain.join("bin/clang"))
        .args(target_flags(target)?)
        .args(["-std=c11", "-O2", "-ffreestanding", "-nostdinc"])
        .args(["-ffunction-sections", "-Wall", "-Werror"])
        // Lean emits labels and temporaries it does not always use.
        .args(["-Wno-unused-label", "-Wno-unused-variable"])
        .args(["-Wno-unused-value", "-Wno-unused-but-set-variable"])
        .arg("-isystem")
        .arg(toolchain.join("include/clang"))
        .arg("-isystem")
        .arg(toolchain.join("include"))
        .arg("-c")
        .arg(&path)
        .arg("-o")
        .arg(&object))?;
    Ok(object)
}

/// Links the core by itself, keeping what its calls reach.
fn link_alone(
    toolchain: &Path,
    script: &Path,
    out: &Path,
    objects: &[PathBuf],
) -> Result<(), Box<dyn Error>> {
    let mut arguments: Vec<OsString> = vec!["--gc-sections".into()];
    for call in &CALLS {
        // Keeps the call; the assertion in `compile` has shown that it exists.
        arguments.push(format!("--undefined=cada_pool_{}", call.name).into());
    }
    run(Command::new(toolchain.join("bin/ld.lld"))
        .args(arguments)
        .args(["--entry", "cada_pool_take", "-T"])
        .arg(script)
        .arg("-o")
        .arg(out.join("alone.elf"))
        .args(objects))
    .map_err(|e| format!("the core does not stand alone: {e}"))?;
    Ok(())
}

/// Writes the Rust declarations.
fn declare(out: &Path) -> Result<(), Box<dyn Error>> {
    let mut text = String::from(
        "// SAFETY: a C assertion built from the same list holds each function to\n\
         // its type here.\n\
         unsafe extern \"C\" {\n",
    );
    for call in &CALLS {
        text.push_str(&format!(
            "    pub(super) fn cada_pool_{}{};\n",
            call.name, call.rust
        ));
    }
    text.push_str("}\n");
    fs::write(out.join("calls.rs"), text)?;
    Ok(())
}

/// The compiler flags that match a Rust target's code generation.
fn target_flags(target: &str) -> Result<&'static [&'static str], String> {
    match target {
        "aarch64-unknown-none-softfloat" => Ok(&[
            "--target=aarch64-unknown-none",
            "-mgeneral-regs-only",
            "-mstrict-align",
        ]),
        "aarch64-unknown-linux-gnu" => Ok(&["--target=aarch64-unknown-linux-gnu", "-fPIC"]),
        "x86_64-unknown-linux-gnu" => Ok(&["--target=x86_64-unknown-linux-gnu", "-fPIC"]),
        other => Err(format!("no compiler flags are recorded for {other}")),
    }
}

/// Runs a tool and returns its output, or what it said when it failed.
fn run(command: &mut Command) -> Result<String, String> {
    let program = command.get_program().to_string_lossy().into_owned();
    let done = command
        .output()
        .map_err(|e| format!("{program}: {e} (`cargo xtask setup` installs the Lean toolchain)"))?;
    let stdout = String::from_utf8_lossy(&done.stdout).into_owned();
    if done.status.success() {
        Ok(stdout)
    } else {
        Err(format!(
            "{program} failed:\n{stdout}{}",
            String::from_utf8_lossy(&done.stderr)
        ))
    }
}
