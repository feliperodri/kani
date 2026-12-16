// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A raw pointer to `x` is taken in the loop's first iteration, and the second passes `x` itself
//! in place to a call that writes `x` through that pointer: Miri has `x` in memory and protects
//! it for the call, so the write is undefined behavior. The protection depends on the pointer
//! taken on an earlier iteration. (Custom MIR, so that the argument is `x` and not a temporary.)

#![feature(custom_mir, core_intrinsics)]
#![allow(internal_features)]
use std::intrinsics::mir::*;

pub struct S(i32);

#[custom_mir(dialect = "runtime", phase = "optimized")]
#[cfg_attr(kani, kani::proof)]
fn ub_in_place_arg_reached_through_loop() {
    mir! {
        let x: S;
        let p: *mut S;
        let n: u8;
        let _unit: ();
        {
            x = S(42);
            n = 1;
            Goto(head)
        }
        head = {
            match n {
                1 => take,
                _ => call,
            }
        }
        take = {
            p = &raw mut x;
            n = 0;
            Goto(head)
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

fn main() {
    ub_in_place_arg_reached_through_loop()
}
