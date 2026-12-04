// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Control for `ub_aggregate_struct_overlap`: the operand overlaps the field it initializes, and is
// read before that field is written; the disabled reference is not used again.
// Custom MIR builds the aggregate straight into the destination; `main` runs it under Miri.
#![feature(custom_mir, core_intrinsics)]
#![allow(internal_features, dead_code)]

use std::intrinsics::mir::*;

#[repr(C)]
struct S {
    a: u8,
    b: u8,
}

#[custom_mir(dialect = "runtime", phase = "optimized")]
fn write_aggregate(destination: *mut S, operand: *const u8) {
    mir! {
        {
            *destination = S { a: *operand, b: 1 };
            RET = ();
            Return()
        }
    }
}

fn body() {
    let mut value = S { a: 0, b: 0 };
    let destination = &raw mut value;
    let operand = unsafe { &*destination.cast::<u8>() };
    write_aggregate(destination, operand);
}

fn main() {
    body();
}

#[cfg(kani)]
#[kani::proof]
fn ok_aggregate_struct_read_first() {
    body();
}
