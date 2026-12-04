// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Control for `ub_aggregate_union_overlap`: the operand is read into a local before the union is
// written, so the reference the write disables is never used again.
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
        let saved: MaybeUninit<u8>;
        {
            saved = *operand;
            *destination = U { a: saved };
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
fn ok_aggregate_union_read_first() {
    body();
}
