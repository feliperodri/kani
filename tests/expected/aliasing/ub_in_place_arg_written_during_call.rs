// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A `move` argument whose place is in memory (`*ptr`) is passed in place: Miri protects the
//! caller's place while the callee runs, so the callee's write to it through `ptr` is undefined
//! behavior. (Miri's `tests/fail/function_calls/arg_inplace_mutate.rs`, with `UnwindUnreachable()`:
//! Kani compiles with `panic=abort`, where rustc's MIR validator rejects `UnwindContinue()`.)

#![feature(custom_mir, core_intrinsics)]
#![allow(internal_features)]
use std::intrinsics::mir::*;
pub struct S(i32);
#[custom_mir(dialect = "runtime", phase = "optimized")]
#[cfg_attr(kani, kani::proof)]
fn ub_in_place_arg_written_during_call() {
    mir! {
        let _unit: ();
        {
            let non_copy = S(42);
            let ptr = std::ptr::addr_of_mut!(non_copy);
            Call(_unit = callee(Move(*ptr), ptr), ReturnTo(after_call), UnwindUnreachable())
        }
        after_call = {
            Return()
        }
    }
}
pub fn callee(x: S, ptr: *mut S) {
    unsafe { ptr.write(S(0)) };
    assert!(x.0 == 42 || x.0 == 0);
}
fn main() {
    ub_in_place_arg_written_during_call()
}
