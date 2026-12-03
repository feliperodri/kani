// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Control for `ub_aggregate_enum_overlap`: the operand reads the enum's tag byte, which an aggregate
// writes last, after reading every operand.
// Custom MIR builds the aggregate straight into the destination; `main` runs it under Miri.
#![feature(custom_mir, core_intrinsics)]
#![allow(internal_features, dead_code)]

use std::intrinsics::mir::*;

#[repr(C, u8)]
enum E {
    A(u8, u8),
    B,
}

#[custom_mir(dialect = "runtime", phase = "optimized")]
fn write_aggregate(destination: *mut E, operand: *const u8) {
    mir! {
        {
            *destination = E::A(1, *operand);
            RET = ();
            Return()
        }
    }
}

fn body() {
    let mut value = E::B;
    let destination = &raw mut value;
    let operand = unsafe { &*destination.cast::<u8>() };
    write_aggregate(destination, operand);
}

fn main() {
    body();
}

#[cfg(kani)]
#[kani::proof]
fn ok_aggregate_enum_tag_last() {
    body();
}
