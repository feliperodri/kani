// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A raw pointer to `x` is taken on one branch only, and after the branches join `x` itself is
//! passed in place to a call that writes `x` through that pointer: Miri has `x` in memory and
//! protects it for the call, so the write is undefined behavior. (Custom MIR, so that the
//! argument is `x` and not a temporary.)

#![feature(custom_mir, core_intrinsics)]
#![allow(internal_features)]
use std::intrinsics::mir::*;

pub struct S(i32);

#[custom_mir(dialect = "runtime", phase = "optimized")]
fn take_on_one_path(n: u8) {
    mir! {
        let x: S;
        let p: *mut S;
        let _unit: ();
        {
            x = S(42);
            match n {
                1 => take,
                _ => call,
            }
        }
        take = {
            p = &raw mut x;
            Goto(call)
        }
        call = {
            Call(_unit = callee(Move(x), p), ReturnTo(done), UnwindUnreachable())
        }
        done = {
            Return()
        }
    }
}

fn callee(x: S, p: *mut S) {
    unsafe { (*p).0 = 0 };
    let _ = x;
}

#[cfg_attr(kani, kani::proof)]
fn ub_in_place_arg_reached_on_one_path() {
    take_on_one_path(std::hint::black_box(1))
}

fn main() {
    ub_in_place_arg_reached_on_one_path()
}
