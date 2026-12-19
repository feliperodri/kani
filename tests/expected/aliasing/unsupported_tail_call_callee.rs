// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! A callee of the harness with an explicit tail call (`become`), which `rustc_public` cannot
//! convert: the aliasing checks' scans of callees (whether a callee only reads) read no such
//! body, and Kani reports the tail call as unsupported instead of panicking.
//! <https://github.com/model-checking/kani/issues/5131>

#![feature(explicit_tail_calls)]
#![allow(incomplete_features)]

fn g(x: *const i32) {
    let _val = unsafe { *x };
}

fn f(_x: *const i32) {
    let local = 0;
    let ptr = &local as *const i32;
    become g(ptr)
}

#[kani::proof]
fn unsupported_tail_call_callee() {
    f(std::ptr::null());
}
