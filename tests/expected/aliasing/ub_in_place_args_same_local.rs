// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The same local moved into two arguments of one call: Miri moves both into memory and protects
//! each in place, so the second protection's read of the local is a foreign access to the first,
//! protected and Active. (Miri's `tests/fail/function_calls/arg_inplace_locals_alias.rs`, with
//! `UnwindUnreachable()`: Kani compiles with `panic=abort`, where rustc's MIR validator rejects
//! `UnwindContinue()`.)

#![feature(custom_mir, core_intrinsics)]
#![allow(internal_features)]
use std::intrinsics::mir::*;

pub struct S(i32);

#[custom_mir(dialect = "runtime", phase = "optimized")]
#[cfg_attr(kani, kani::proof)]
fn ub_in_place_args_same_local() {
    mir! {
        let _unit: ();
        {
            let staging = S(42); // This forces `staging` into memory...
            let non_copy = staging; // ... so we move it to a non-inmemory local here.
            // This specifically uses a type with scalar representation to tempt Miri to use the
            // efficient way of storing local variables (outside adressable memory).
            Call(
                _unit = callee(Move(non_copy), Move(non_copy)),
                ReturnTo(after_call),
                UnwindUnreachable()
            )
        }
        after_call = {
            Return()
        }
    }
}

#[expect(unused_variables, unused_assignments)]
fn callee(x: S, mut y: S) {
    // With the setup above, if `x` and `y` are both moved,
    // then writing to `y` will change the value stored in `x`!
    y.0 = 0;
    assert_eq!(x.0, 42);
}
fn main() {
    ub_in_place_args_same_local()
}
