// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The operand of field `b` reads field `a`'s byte through a parent of the destination's tag, after
// field `a` was written: under Tree Borrows that read only freezes the destination there, which is
// not written again (writing the whole value after the fields would be a false positive). Stacked
// Borrows reports the raw pointer's use after the `&mut` was created.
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
    let operand = (&raw const value).cast::<u8>();
    let destination = &raw mut *(&mut value);
    write_aggregate(destination, operand);
}

fn main() {
    body();
}

#[cfg(kani)]
#[kani::proof]
fn sb_only_aggregate_struct_parent_read() {
    body();
}
