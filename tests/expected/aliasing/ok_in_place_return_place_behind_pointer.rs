// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A call whose destination is behind a pointer (`*ptr`): the return place is protected while the
//! callee runs, but nothing else accesses it, and the returned value is written once the protector
//! ended. (Miri's `tests/pass/function_calls/return_place_on_heap.rs`, with `UnwindUnreachable()`:
//! Kani compiles with `panic=abort`, where rustc's MIR validator rejects `UnwindContinue()`.)

#![feature(core_intrinsics)]
#![feature(custom_mir)]
#![allow(internal_features)]
use std::intrinsics::mir::*;

// Make sure calls with the return place "on the heap" work.
#[custom_mir(dialect = "runtime", phase = "optimized")]
#[cfg_attr(kani, kani::proof)]
fn ok_in_place_return_place_behind_pointer() {
    mir! {
        {
            let x = 0;
            let ptr = &raw mut x;
            Call(*ptr = myfun(), ReturnTo(after_call), UnwindUnreachable())
        }

        after_call = {
            Return()
        }
    }
}

fn myfun() -> i32 {
    13
}
fn main() {
    ok_in_place_return_place_behind_pointer()
}
