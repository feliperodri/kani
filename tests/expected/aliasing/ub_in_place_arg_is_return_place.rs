// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A local moved into an argument of a call that also returns into it: Miri protects the argument
//! in place, then the return place, whose protection reads the protected argument. (Miri's
//! `tests/fail/function_calls/arg_inplace_locals_alias_ret.rs`, with `UnwindUnreachable()`: Kani
//! compiles with `panic=abort`, where rustc's MIR validator rejects `UnwindContinue()`.)

#![feature(custom_mir, core_intrinsics)]
#![allow(internal_features)]
use std::intrinsics::mir::*;

#[allow(unused)]
pub struct S(i32);

#[custom_mir(dialect = "runtime", phase = "optimized")]
#[cfg_attr(kani, kani::proof)]
fn ub_in_place_arg_is_return_place() {
    mir! {
        let _unit: ();
        {
            let staging = S(42); // This forces `staging` into memory...
            let _non_copy = staging; // ... so we move it to a non-inmemory local here.
            // This specifically uses a type with scalar representation to tempt Miri to use the
            // efficient way of storing local variables (outside adressable memory).
            Call(_non_copy = callee(Move(_non_copy)), ReturnTo(after_call), UnwindUnreachable())
        }
        after_call = {
            Return()
        }
    }
}

fn callee(x: S) -> S {
    x
}
fn main() {
    ub_in_place_arg_is_return_place()
}
