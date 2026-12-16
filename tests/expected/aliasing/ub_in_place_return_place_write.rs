// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The caller's return place is in memory: Miri protects it while the callee runs, so the callee's
//! write to it through a pointer is undefined behavior. (Miri's
//! `tests/fail/function_calls/return_pointer_aliasing_write.rs`, with `UnwindUnreachable()`: Kani
//! compiles with `panic=abort`, where rustc's MIR validator rejects `UnwindContinue()`.)

#![feature(core_intrinsics)]
#![feature(custom_mir)]
#![allow(internal_features)]
use std::intrinsics::mir::*;

#[custom_mir(dialect = "runtime", phase = "optimized")]
#[cfg_attr(kani, kani::proof)]
fn ub_in_place_return_place_write() {
    mir! {
        {
            let _x = 0;
            let ptr = &raw mut _x;
            // We arrange for `myfun` to have a pointer that aliases
            // its return place. Writing to that pointer is UB.
            Call(_x = myfun(ptr), ReturnTo(after_call), UnwindUnreachable())
        }

        after_call = {
            Return()
        }
    }
}

fn myfun(ptr: *mut i32) -> i32 {
    // This overwrites the return place, which shouldn't be possible through another pointer.
    unsafe { ptr.write(0) };
    13
}
fn main() {
    ub_in_place_return_place_write()
}
