// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// An aggregate written in place writes each field after reading its operand, in field order: the
// operand of field `b` reads, through a shared reference, the byte that writing field `a` just
// disabled it on.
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
            *destination = S { a: 1, b: *operand };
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
fn ub_aggregate_struct_overlap() {
    body();
}
