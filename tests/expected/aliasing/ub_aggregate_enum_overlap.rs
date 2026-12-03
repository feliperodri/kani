// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// As `ub_aggregate_struct_overlap`, for an enum variant: the second operand reads the first field's
// byte, which writing that field disabled its reference on.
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
    let operand = unsafe { &*destination.cast::<u8>().add(1) };
    write_aggregate(destination, operand);
}

fn main() {
    body();
}

#[cfg(kani)]
#[kani::proof]
fn ub_aggregate_enum_overlap() {
    body();
}
