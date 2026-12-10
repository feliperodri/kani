// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Writing field `a` sets the index local `i` to 1 before Miri evaluates the operand of field `b`,
// which then reads `(*q)[1]`, where a foreign write disabled the tag of `q`. The checks read the
// operands before the statement, at the locations they have then (`(*q)[0]`), so the statement is
// unsupported.
// Custom MIR builds the aggregate straight into the destination; `main` runs it under Miri.
#![feature(custom_mir, core_intrinsics)]
#![allow(internal_features, dead_code)]

use std::intrinsics::mir::*;

#[repr(C)]
struct S {
    a: u32,
    b: u32,
}

// The destination `*d` covers the index local `i`.
#[custom_mir(dialect = "runtime", phase = "optimized")]
fn write_aggregate(q: *const [u32; 2]) {
    mir! {
        let i: usize;
        let t: *mut usize;
        let d: *mut S;
        {
            i = 0;
            t = &raw mut i;
            d = t as *mut S;
            *d = S { a: 1, b: (*q)[i] };
            RET = ();
            Return()
        }
    }
}

fn body() {
    let mut array = [10u32, 20u32];
    let r = &mut array;
    let q = r as *mut [u32; 2] as *const [u32; 2];
    let s = &mut array;
    s[1] = 5; // A foreign write for `q`, at `array[1]` only.
    write_aggregate(q);
}

fn main() {
    body();
}

#[cfg(kani)]
#[kani::proof]
fn ub_aggregate_index_overlap() {
    body();
}
