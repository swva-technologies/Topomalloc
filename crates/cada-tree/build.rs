// SPDX-License-Identifier: MIT
//! Links the proved block tree. `crates/build/core.rs` says how.

#[path = "../build/core.rs"]
mod core;

use core::{Call, Core};

/// Every call of the core.
const CALLS: &[Call] = &[
    Call {
        name: "start",
        module: "TreeStart",
        rust: "(min_order: u64, roots: u64, words: u64, memory: *mut u64) -> *mut u64",
        c: "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *)",
    },
    Call {
        name: "plan",
        module: "TreePlan",
        rust: "(tree: *mut u64, order: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "commit",
        module: "BlockTree",
        rust: "(tree: *mut u64, kind: u64, offset: u64, order: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t, uint64_t, uint64_t)",
    },
    Call {
        name: "take",
        module: "TreeTake",
        rust: "(tree: *mut u64, order: u64) -> *mut u64",
        c: "lean_object *(lean_object *, uint64_t)",
    },
    Call {
        name: "place",
        module: "TreePlace",
        rust: "(words: u64, demands_at: u64, demands: u64, tree: *mut u64) -> *mut u64",
        c: "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *)",
    },
];

fn main() {
    Core {
        prefix: "cada_tree",
        modules: &[
            "Word",
            "NodeWord",
            "TreeEdit",
            "BlockTree",
            "TreePlan",
            "TreeTake",
            "TreePlace",
            "TreeStart",
        ],
        borrowed: &[],
        calls: CALLS,
    }
    .link();
}
