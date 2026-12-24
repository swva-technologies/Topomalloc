// SPDX-License-Identifier: MIT
//! Implementations of the xtask subcommands. Each returns an [`Outcome`]; `ci`
//! composes the others into the exact sequence CI runs.

use std::path::Path;

use crate::util::{have, Outcome, Runner};

/// Directories never scanned by the built-in file checks (build outputs, VCS).
const SKIP_DIRS: &[&str] = &["target", ".git", ".lake", "node_modules"];

/// True if `args` contains the bare `flag`.
fn has_flag(args: &[String], flag: &str) -> bool {
    args.iter().any(|a| a == flag)
}

// ---------------------------------------------------------------------------

/// `setup [--verify]` — install (or, with `--verify`, just check) the pinned
/// toolchains. Idempotent.
pub fn setup(root: &Path, args: &[String]) -> Outcome {
    let mut r = Runner::new(root);
    let rust_ok = have("cargo") && have("rustc");
    r.record("rust toolchain present", rust_ok);

    if has_flag(args, "--verify") {
        let lake = have("lake");
        println!("\nxtask setup: ready (rust={rust_ok}, lean={lake})");
        return r.finish();
    }

    // Best-effort: the download must not fail `setup`, and a dev box may not
    // want Lean. CI installs it for real.
    r.run_optional("lean toolchain", "bash", &["scripts/setup_lean.sh"]);
    r.finish()
}

/// `build` — build the Rust crates and the Lean package.
pub fn build(root: &Path) -> Outcome {
    let mut r = Runner::new(root);
    r.run("cargo build", "cargo", &["build", "--workspace"]);
    lean_steps(&mut r);
    r.finish()
}

/// `gen [--check]` — run the size-class generator; `--check` is the G-table gate.
pub fn gen(root: &Path, args: &[String]) -> Outcome {
    let mut r = Runner::new(root);
    let mut a = vec!["run", "-q", "-p", "size-class-gen"];
    if has_flag(args, "--check") {
        a.push("--");
        a.push("--check");
    }
    r.run("size-class-gen", "cargo", &a);
    r.finish()
}

/// `test` — run the Rust tests. The Lean checks run in `lean`.
pub fn test(root: &Path) -> Outcome {
    let mut r = Runner::new(root);
    r.run("workspace tests", "cargo", &["test", "--workspace"]);
    r.finish()
}

/// `image` — replay the specification against the cores on their real target and
/// hold each call to its instruction budget.
pub fn image(root: &Path) -> Outcome {
    let mut r = Runner::new(root);
    image_steps(&mut r);
    r.finish()
}

/// `fmt [--check]` — rustfmt across the workspace.
pub fn fmt(root: &Path, args: &[String]) -> Outcome {
    let mut r = Runner::new(root);
    let mut a = vec!["fmt", "--all"];
    if has_flag(args, "--check") {
        a.push("--");
        a.push("--check");
    }
    r.run("rustfmt", "cargo", &a);
    r.finish()
}

/// `lint` — clippy, SPDX, Lean style, markdownlint, shellcheck, deny.
pub fn lint(root: &Path) -> Outcome {
    let mut r = Runner::new(root);
    lint_steps(&mut r, root);
    r.finish()
}

/// `lean` — build the Lean package, run `lake exe check` and the audit.
pub fn lean(root: &Path) -> Outcome {
    let mut r = Runner::new(root);
    lean_steps(&mut r);
    r.finish()
}

/// `ci` — the exact sequence CI runs, end to end and locally reproducible.
pub fn ci(root: &Path) -> Outcome {
    let mut r = Runner::new(root);
    r.run(
        "rustfmt --check",
        "cargo",
        &["fmt", "--all", "--", "--check"],
    );
    r.run(
        "gen --check (G-table)",
        "cargo",
        &["run", "-q", "-p", "size-class-gen", "--", "--check"],
    );
    lint_steps(&mut r, root);
    r.run("workspace tests", "cargo", &["test", "--workspace"]);
    image_steps(&mut r);
    doc_steps(&mut r);
    lean_steps(&mut r);
    r.finish()
}

/// `doc` — build the docs with `-D warnings` to catch broken intra-doc links.
pub fn doc(root: &Path) -> Outcome {
    let mut r = Runner::new(root);
    doc_steps(&mut r);
    r.finish()
}

/// `deny` — supply-chain audit (licenses, advisories, bans) via cargo-deny.
pub fn deny(root: &Path) -> Outcome {
    let mut r = Runner::new(root);
    deny_step(&mut r);
    r.finish()
}

// ---------------------------------------------------------------------------
// Shared step groups.

fn lint_steps(r: &mut Runner<'_>, root: &Path) {
    r.run(
        "clippy -D warnings",
        "cargo",
        &[
            "clippy",
            "--workspace",
            "--all-targets",
            "--",
            "-D",
            "warnings",
        ],
    );
    r.run(
        "clippy -D warnings, for the cores' target",
        "cargo",
        &[
            "clippy",
            "--target",
            TARGET,
            "-p",
            "cada-pool",
            "-p",
            "cada-tree",
            "-p",
            "cada-heap",
            "-p",
            "cada-image",
            "--",
            "-D",
            "warnings",
        ],
    );
    r.record("SPDX headers", check_spdx(root));
    r.record("Lean style", check_lean_style(root));
    markdownlint_step(r);
    shellcheck_step(r, root);
    deny_step(r);
}

fn markdownlint_step(r: &mut Runner<'_>) {
    if have("markdownlint-cli2") {
        r.run(
            "markdownlint",
            "markdownlint-cli2",
            &["**/*.md", "!**/target/**", "!**/.lake/**"],
        );
    } else if have("markdownlint") {
        r.run(
            "markdownlint",
            "markdownlint",
            &["planning", "docs", "README.md", "CONTRIBUTING.md"],
        );
    } else {
        r.note(
            "markdownlint not found; skipping (CI runs it). Install: npm i -g markdownlint-cli2",
        );
    }
}

/// Build and check the Lean package. A missing `lake` is a non-fatal skip here, so
/// that the size-class tools work without Lean; CI installs it.
fn lean_steps(r: &mut Runner<'_>) {
    if !have("lake") {
        r.note("lake not found; skipping the Lean build and checks (`cargo xtask setup` installs it; CI runs them).");
        return;
    }
    r.run("lake build", "lake", &["build"]);
    r.run("lake exe check", "lake", &["exe", "check"]);
    // `lake build` has already run the audit, but a cached build would not notice
    // a new file that nothing imports.
    r.run("Cada audit", "lake", &["lean", "lean/CadaAudit/Audit.lean"]);
    r.run(
        "compiled-core audit",
        "lake",
        &["lean", "lean/CadaAudit/Compiled.lean"],
    );
}

/// Where the cores run.
const TARGET: &str = "aarch64-unknown-none-softfloat";

/// Build the bare-metal test program and run it. A missing QEMU is a non-fatal
/// skip; CI installs it.
fn image_steps(r: &mut Runner<'_>) {
    let built = r.run(
        "build the cores for their target",
        "cargo",
        &["build", "--release", "--target", TARGET, "-p", "cada-image"],
    );
    if !have("qemu-system-aarch64") {
        r.note("qemu-system-aarch64 not found; skipping the run (CI runs it). Install: apt-get install qemu-system-arm");
        return;
    }
    if !built {
        return;
    }
    let program = format!("target/{TARGET}/release/cada-image");
    // `-icount` makes the instruction counts exact. `timeout` ends a hang.
    r.run(
        "replay on an emulated Cortex-A76",
        "timeout",
        &[
            "120",
            "qemu-system-aarch64",
            "-machine",
            "virt",
            "-cpu",
            "cortex-a76",
            "-m",
            "128M",
            "-icount",
            "shift=0",
            "-nodefaults",
            "-nographic",
            "-semihosting-config",
            "enable=on,target=native",
            "-kernel",
            &program,
        ],
    );
}

/// Whether the first few lines of a file carry an SPDX identifier (pure; tested).
fn has_spdx_header(content: &str) -> bool {
    content
        .lines()
        .take(5)
        .any(|l| l.contains("SPDX-License-Identifier:"))
}

/// Verify every source/config file carries an `SPDX-License-Identifier` header.
fn check_spdx(root: &Path) -> bool {
    const EXTS: &[&str] = &["rs", "lean", "h", "c", "sh", "toml", "yml", "yaml"];
    let mut missing = Vec::new();
    visit_files(root, SKIP_DIRS, &mut |path| {
        let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
        if !EXTS.contains(&ext) {
            return;
        }
        let content = std::fs::read_to_string(path).unwrap_or_default();
        if !has_spdx_header(&content) {
            missing.push(path.display().to_string());
        }
    });
    if missing.is_empty() {
        println!("  · SPDX: every source/config file carries a license header");
        true
    } else {
        for m in &missing {
            eprintln!("  ✗ missing SPDX-License-Identifier header: {m}");
        }
        false
    }
}

/// Lean-style issues in one file's content (pure; tested): hard tabs, trailing
/// whitespace, missing final newline. Returns `(line_or_0, reason)` pairs.
fn lean_style_issues(content: &str) -> Vec<(usize, &'static str)> {
    let mut issues = Vec::new();
    for (i, line) in content.lines().enumerate() {
        if line.contains('\t') {
            issues.push((i + 1, "hard tab"));
        }
        if line.len() != line.trim_end().len() {
            issues.push((i + 1, "trailing whitespace"));
        }
    }
    if !content.is_empty() && !content.ends_with('\n') {
        issues.push((0, "missing final newline"));
    }
    issues
}

/// Built-in Lean style check (W0-6): no hard tabs, no trailing whitespace, and a
/// trailing newline. Richer semantic Lean lints arrive with plan 02.
fn check_lean_style(root: &Path) -> bool {
    let mut issues = Vec::new();
    visit_files(root, SKIP_DIRS, &mut |path| {
        if path.extension().and_then(|e| e.to_str()) != Some("lean") {
            return;
        }
        let Ok(content) = std::fs::read_to_string(path) else {
            return;
        };
        for (line, reason) in lean_style_issues(&content) {
            issues.push(format!("{}:{}: {reason}", path.display(), line));
        }
    });
    if issues.is_empty() {
        println!("  · Lean style: no tabs / trailing whitespace; files end with a newline");
        true
    } else {
        for it in issues.iter().take(50) {
            eprintln!("  ✗ Lean style: {it}");
        }
        false
    }
}

/// Run `shellcheck` over every `.sh` file, if it is installed.
fn shellcheck_step(r: &mut Runner<'_>, root: &Path) {
    if !have("shellcheck") {
        r.note("shellcheck not found; skipping (CI runs it). Install: apt-get install shellcheck");
        return;
    }
    let files = collect_files(root, &["sh"]);
    if files.is_empty() {
        return;
    }
    let strs: Vec<String> = files.iter().map(|p| p.display().to_string()).collect();
    let mut args: Vec<&str> = vec!["--severity=warning"];
    args.extend(strs.iter().map(String::as_str));
    r.run("shellcheck", "shellcheck", &args);
}

/// Collect files with one of `exts` under `root` (sorted, skipping build dirs).
fn collect_files(root: &Path, exts: &[&str]) -> Vec<std::path::PathBuf> {
    let mut out = Vec::new();
    visit_files(root, SKIP_DIRS, &mut |path| {
        if let Some(ext) = path.extension().and_then(|e| e.to_str()) {
            if exts.contains(&ext) {
                out.push(path.to_path_buf());
            }
        }
    });
    out.sort();
    out
}

/// Build the docs with broken-link detection (`RUSTDOCFLAGS=-D warnings`).
fn doc_steps(r: &mut Runner<'_>) {
    // Propagates to the child cargo; a broken intra-doc link then fails the build.
    std::env::set_var("RUSTDOCFLAGS", "-D warnings");
    r.run(
        "cargo doc (-D warnings)",
        "cargo",
        &["doc", "--no-deps", "--workspace"],
    );
}

/// Run cargo-deny (licenses + advisories + bans), if it is installed.
fn deny_step(r: &mut Runner<'_>) {
    if !have("cargo-deny") {
        r.note("cargo-deny not found; skipping (CI runs it). Install: cargo install cargo-deny");
        return;
    }
    r.run("cargo deny check", "cargo", &["deny", "check"]);
}

/// Recursively visit files under `dir`, skipping any directory named in `skip`.
fn visit_files(dir: &Path, skip: &[&str], f: &mut impl FnMut(&Path)) {
    let entries = match std::fs::read_dir(dir) {
        Ok(e) => e,
        Err(_) => return,
    };
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        let name = name.to_string_lossy();
        if path.is_dir() {
            if skip.contains(&name.as_ref()) {
                continue;
            }
            visit_files(&path, skip, f);
        } else {
            f(&path);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn flag_parsing() {
        let a = ["gen".to_string(), "--check".to_string()];
        assert!(has_flag(&a, "--check"));
        assert!(!has_flag(&a, "--nope"));
    }

    #[test]
    fn spdx_header_detection() {
        assert!(has_spdx_header(
            "// SPDX-License-Identifier: MIT\nfn main() {}\n"
        ));
        assert!(has_spdx_header(
            "#!/bin/sh\n# SPDX-License-Identifier: GPL-3.0-or-later\n"
        ));
        // Beyond the first 5 lines does not count.
        assert!(!has_spdx_header(
            "a\nb\nc\nd\ne\n// SPDX-License-Identifier: MIT\n"
        ));
        assert!(!has_spdx_header(""));
    }

    #[test]
    fn lean_style_detection() {
        assert!(lean_style_issues("def x := 1\n").is_empty());
        assert_eq!(
            lean_style_issues("def x := 1\tfoo\n"),
            vec![(1, "hard tab")]
        );
        assert_eq!(
            lean_style_issues("def x := 1 \n"),
            vec![(1, "trailing whitespace")]
        );
        assert_eq!(
            lean_style_issues("def x := 1"),
            vec![(0, "missing final newline")]
        );
    }
}
