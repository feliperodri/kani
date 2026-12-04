// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// As `ub_aggregate_struct_overlap`, for an array: the second element's operand reads the first
// element, which writing it disabled the reference on.
// Custom MIR builds the aggregate straight into the destination; `main` runs it under Miri.
#![feature(custom_mir, core_intrinsics)]
#![allow(internal_features, dead_code)]

use std::intrinsics::mir::*;

#[custom_mir(dialect = "runtime", phase = "optimized")]
fn write_aggregate(destination: *mut [u8; 2], operand: *const u8) {
    mir! {
        {
            *destination = [1, *operand];
            RET = ();
            Return()
        }
    }
}

fn body() {
    let mut value = [0u8; 2];
    let destination = &raw mut value;
    let operand = unsafe { &*destination.cast::<u8>() };
    write_aggregate(destination, operand);
}

fn main() {
    body();
}

#[cfg(kani)]
#[kani::proof]
fn ub_aggregate_array_overlap() {
    body();
}
