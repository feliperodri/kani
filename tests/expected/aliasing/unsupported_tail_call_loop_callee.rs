// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts

//! As `unsupported_tail_call_callee`, with the callee in a loop with a contract, whose roots the
//! aliasing checks choose by scanning the loop's callees: the scan reads no body with an explicit
//! tail call, and Kani reports the tail call as unsupported instead of panicking.
//! <https://github.com/model-checking/kani/issues/5131>

#![feature(explicit_tail_calls)]
#![allow(incomplete_features)]
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

fn g(x: u32) -> u32 {
    x + 1
}

fn f(x: u32) -> u32 {
    become g(x)
}

#[kani::proof]
fn unsupported_tail_call_loop_callee() {
    let mut i: u32 = 0;
    let mut s: u32 = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        s = f(s);
        i += 1;
    }
    assert!(s == 2);
}
