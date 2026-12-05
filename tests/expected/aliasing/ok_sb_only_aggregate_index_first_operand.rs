// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// As `ub_aggregate_index_first_operand`, with the foreign write at `array[1]`, which the operand
// does not read (writing field `b` afterwards does not change where it read).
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
            *d = S { a: (*q)[i], b: 1 };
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
fn sb_only_aggregate_index_first_operand() {
    body();
}
