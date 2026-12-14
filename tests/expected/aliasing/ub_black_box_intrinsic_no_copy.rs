// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! The intrinsic `black_box` applied to a reference whose tag a raw pointer also holds, with no
//! copy in between (custom MIR, as optimized MIR can have it). Miri copies the argument into the
//! result with a retag, so the result is a child of `r`: the write through `raw`, which has `r`'s
//! tag, disables it, and the write through the result after that is UB.

#![feature(core_intrinsics, custom_mir)]
#![allow(internal_features)]
extern crate core;
use core::intrinsics::mir::*;

#[custom_mir(dialect = "runtime", phase = "optimized")]
fn stale(x: &mut i32) {
    mir! {
        let r: &mut i32;
        let raw: *mut i32;
        let r2: &mut i32;
        {
            r = &mut *x;
            raw = core::ptr::addr_of_mut!(*r);
            Call(r2 = core::intrinsics::black_box(Move(r)), ReturnTo(bb1), UnwindUnreachable())
        }
        bb1 = {
            *raw = 1;
            *r2 = 2;
            Return()
        }
    }
}

#[kani::proof]
fn ub_black_box_intrinsic_no_copy() {
    let mut x = 0i32;
    stale(&mut x);
}
