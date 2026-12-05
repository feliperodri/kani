// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// As `sb_only_aggregate_struct_parent_read`, for a union: the operand reads a byte outside the active
// field through a parent of the destination's tag, after the whole-union write; only the active
// field is written after the read.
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
    let operand = unsafe { (&raw const value).cast::<MaybeUninit<u8>>().add(1) };
    let destination = &raw mut *(&mut value);
    write_aggregate(destination, operand);
}

fn main() {
    body();
}

#[cfg(kani)]
#[kani::proof]
fn sb_only_aggregate_union_parent_read() {
    body();
}
