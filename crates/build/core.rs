// SPDX-License-Identifier: MIT
//! Compiles a proved core and links it into the crate whose build script includes
//! this file. It is one file, not a crate, so that a core's crate has no
//! dependencies, not even to build.
//!
//! 1. Lake compiles the core's Lean modules to C, checking their proofs.
//! 2. The C compiler in Lean's own toolchain compiles that C for the Rust target.
//! 3. The same toolchain's linker links the core by itself, by `alone.ld`. That
//!    fails if the core needs anything from Lean's runtime.
//!
//! [`Core::calls`] is the one list of the core's calls. It gives both the Rust
//! declarations and a C assertion on each function Lean generated, so the two
//! sides cannot disagree about a type.

use std::env;
use std::error::Error;
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// A core to link.
pub(crate) struct Core {
    /// What the symbols its `@[export]`s name start with, without the last `_`.
    pub(crate) prefix: &'static str,
    /// The Lean modules with code that runs.
    pub(crate) modules: &'static [&'static str],
    /// The modules of another core that this one calls. They are part of the check
    /// that it stands alone, but that core's own crate links them.
    pub(crate) borrowed: &'static [&'static str],
    /// Every call of the core.
    pub(crate) calls: &'static [Call],
    /// The calls that only read, each with the symbol Lean gave it. Lean lets such a
    /// function borrow the caller's memory only when it has no `@[export]`.
    pub(crate) readers: &'static [(&'static str, &'static str)],
}

/// One call of a core.
pub(crate) struct Call {
    /// The symbol its `@[export]` names, or [`Core::readers`] gives it, without the prefix.
    pub(crate) name: &'static str,
    /// The module that defines it.
    pub(crate) module: &'static str,
    /// Its type in Rust.
    pub(crate) rust: &'static str,
    /// Its type in C. Lean's `lean_object *` is the caller's memory.
    pub(crate) c: &'static str,
}

impl Core {
    /// Builds and links the core, or stops the build and says why.
    pub(crate) fn link(&self) {
        if let Err(e) = self.build() {
            eprintln!("{e}");
            std::process::exit(1);
        }
    }

    fn build(&self) -> Result<(), Box<dyn Error>> {
        let here = PathBuf::from(env::var("CARGO_MANIFEST_DIR")?);
        let root = here.join("../..").canonicalize()?;
        let out = PathBuf::from(env::var("OUT_DIR")?);
        for input in [
            "crates/build",
            "lean/Cada",
            "lakefile.toml",
            "lean-toolchain",
        ] {
            println!("cargo::rerun-if-changed={}", root.join(input).display());
        }
        println!("cargo::rerun-if-changed=build.rs");

        // Cargo runs the build scripts of two cores at once, but Lake must not run twice.
        fs::create_dir_all(root.join(".lake"))?;
        let turn = fs::File::create(root.join(".lake/cada-build.lock"))?;
        turn.lock()?;
        let mut lake = Command::new("lake");
        lake.arg("build").current_dir(&root);
        for module in self.modules.iter().chain(self.borrowed) {
            lake.arg(format!("Cada.Core.{module}:c"));
        }
        run(&mut lake)?;
        let prefix = run(Command::new("lake")
            .args(["env", "lean", "--print-prefix"])
            .current_dir(&root))?;
        turn.unlock()?;
        let toolchain = Path::new(prefix.trim());

        let target = env::var("TARGET")?;
        let mut objects = Vec::new();
        for module in self.modules {
            objects.push(self.compile(&root, toolchain, &out, &target, module)?);
        }
        let mut whole = objects.clone();
        for module in self.borrowed {
            whole.push(self.compile(&root, toolchain, &out, &target, module)?);
        }
        self.link_alone(toolchain, &root.join("crates/build/alone.ld"), &out, &whole)?;

        let archive = out.join(format!("lib{}_core.a", self.prefix));
        if archive.exists() {
            fs::remove_file(&archive)?;
        }
        run(Command::new(toolchain.join("bin/llvm-ar"))
            .arg("rcs")
            .arg(&archive)
            .args(&objects))?;
        self.declare(&out)?;
        println!("cargo::rustc-link-search=native={}", out.display());
        println!("cargo::rustc-link-lib=static={}_core", self.prefix);
        Ok(())
    }

    /// Compiles one module's C, with an assertion on the type of each of its calls.
    fn compile(
        &self,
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
        for call in self.calls.iter().filter(|call| call.module == module) {
            let (prefix, name, c) = (self.prefix, call.name, call.c);
            if let Some((_, symbol)) = self.readers.iter().find(|(reader, _)| *reader == name) {
                // A second name for the same function. It does not compile if Lean gave
                // the function another symbol.
                source.push_str(&format!(
                    "extern __typeof__({symbol}) {prefix}_{name} \
                     __attribute__((alias(\"{symbol}\")));\n"
                ));
            }
            source.push_str(&format!(
                "_Static_assert(__builtin_types_compatible_p(__typeof__({prefix}_{name}), {c}), \
                 \"{prefix}_{name} is not {c}\");\n"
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
        &self,
        toolchain: &Path,
        script: &Path,
        out: &Path,
        objects: &[PathBuf],
    ) -> Result<(), Box<dyn Error>> {
        let mut arguments: Vec<OsString> = vec!["--gc-sections".into()];
        for call in self.calls {
            // Keeps the call; the assertion in `compile` has shown that it exists.
            arguments.push(format!("--undefined={}_{}", self.prefix, call.name).into());
        }
        run(Command::new(toolchain.join("bin/ld.lld"))
            .args(arguments)
            .args(["--entry", "0", "-T"])
            .arg(script)
            .arg("-o")
            .arg(out.join("alone.elf"))
            .args(objects))
        .map_err(|e| format!("the core does not stand alone: {e}"))?;
        Ok(())
    }

    /// Writes the Rust declarations.
    fn declare(&self, out: &Path) -> Result<(), Box<dyn Error>> {
        let mut text = String::from(
            "// SAFETY: a C assertion built from the same list holds each function to\n\
             // its type here.\n\
             unsafe extern \"C\" {\n",
        );
        for call in self.calls {
            text.push_str(&format!(
                "    pub(super) fn {}_{}{};\n",
                self.prefix, call.name, call.rust
            ));
        }
        text.push_str("}\n");
        fs::write(out.join("calls.rs"), text)?;
        Ok(())
    }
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
