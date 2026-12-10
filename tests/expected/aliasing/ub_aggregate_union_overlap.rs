// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// An aggregate written in place into a union first writes the whole union (Miri's `write_uninit`),
// then reads the operand: a shared reference to a byte outside the active field, read by the
// operand, was disabled by that write.
// Custom MIR builds the aggregate straight into the destination; `main` runs it under Miri.
#![feature(custom_mir, core_intrinsics)]
#![allow(internal_features, dead_code)]

use std::intrinsics::mir::*;
use std::mem::MaybeUninit;

union U {
    a: MaybeUninit<u8>,
    b: u32,
}

#[custom_mir(dialect = "runtime", phase = "optimized")]
fn write_aggregate(destination: *mut U, operand: *const MaybeUninit<u8>) {
    mir! {
        {
            *destination = U { a: *operand };
            RET = ();
            Return()
        }
    }
}

fn body() {
    let mut value = U { b: 0 };
    let destination = &raw mut value;
    let operand = unsafe { &*destination.cast::<MaybeUninit<u8>>().add(1) };
    write_aggregate(destination, operand);
}

fn main() {
    body();
}

#[cfg(kani)]
#[kani::proof]
fn ub_aggregate_union_overlap() {
    body();
}
