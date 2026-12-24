// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! An aggregate built in place into a promoted value's memory, which is read-only, through a
//! raw-pointer constant with the root tag of its allocation: its operand reads through a pointer
//! into the destination, so the checks write the destination's fields' bytes one by one, which the
//! borrow rules allow for the root, but the allocation is read-only, so the writes are undefined
//! behavior whatever the pointer's tag (Miri: UB, "writing to allocN which is read-only"). Custom
//! MIR builds the aggregate straight into the destination; `main` runs it under Miri.
#![feature(custom_mir, core_intrinsics)]
#![allow(internal_features, dead_code)]

use std::intrinsics::mir::*;

#[repr(C)]
struct S {
    a: u8,
    b: u8,
}

const P: *const S = &S { a: 1, b: 2 };

#[custom_mir(dialect = "runtime", phase = "optimized")]
fn write_aggregate(destination: *mut S, operand: *const u8) {
    mir! {
        {
            *destination = S { a: 3, b: *operand };
            RET = ();
            Return()
        }
    }
}

#[cfg_attr(kani, kani::proof)]
fn main() {
    let destination = P as *mut S;
    let operand = unsafe { (destination as *const u8).add(1) };
    write_aggregate(destination, operand);
}
