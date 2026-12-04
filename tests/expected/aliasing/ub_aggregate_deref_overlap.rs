// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The destination `*d` covers the pointer local `p` that the operand of field `b` dereferences:
// writing field `a` overwrites half of `p` before Miri evaluates `*p`, which then goes through a
// pointer without provenance. The checks read the operands before the statement, through the old
// `p`, so the statement is unsupported.
// Custom MIR builds the aggregate straight into the destination; `main` runs it under Miri.
#![feature(custom_mir, core_intrinsics)]
#![allow(internal_features, dead_code)]

use std::intrinsics::mir::*;

#[repr(C)]
struct S {
    a: u32,
    b: u32,
}

#[custom_mir(dialect = "runtime", phase = "optimized")]
fn write_aggregate(q: *const u32) {
    mir! {
        let p: *const u32;
        let t: *mut *const u32;
        let d: *mut S;
        {
            p = q;
            t = &raw mut p;
            d = t as *mut S;
            *d = S { a: 1, b: *p };
            RET = ();
            Return()
        }
    }
}

fn body() {
    let value = 10u32;
    write_aggregate(&raw const value);
}

fn main() {
    body();
}

#[cfg(kani)]
#[kani::proof]
fn ub_aggregate_deref_overlap() {
    body();
}
