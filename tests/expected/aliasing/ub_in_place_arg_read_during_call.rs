// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A `move` argument passed in place (`*ptr`): the callee's read of the caller's place through
//! `ptr` is a foreign read of the protected, Active place. (Miri's
//! `tests/fail/function_calls/arg_inplace_observe_during.rs`, with `UnwindUnreachable()`: Kani
//! compiles with `panic=abort`, where rustc's MIR validator rejects `UnwindContinue()`.)

#![feature(custom_mir, core_intrinsics)]
#![allow(internal_features)]
use std::intrinsics::mir::*;

pub struct S(i32);

#[custom_mir(dialect = "runtime", phase = "optimized")]
#[cfg_attr(kani, kani::proof)]
fn ub_in_place_arg_read_during_call() {
    mir! {
        let _unit: ();
        {
            let non_copy = S(42);
            let ptr = std::ptr::addr_of_mut!(non_copy);
            // This could change `non_copy` in-place
            Call(_unit = change_arg(Move(*ptr), ptr), ReturnTo(after_call), UnwindUnreachable())
        }
        after_call = {
            Return()
        }

    }
}

#[expect(unused_variables, unused_assignments)]
fn change_arg(mut x: S, ptr: *mut S) {
    x.0 = 0;
    // If `x` got passed in-place, we'd see the write through `ptr`!
    // Make sure we are not allowed to do that read.
    unsafe { ptr.read() };
}
fn main() {
    ub_in_place_arg_read_during_call()
}
