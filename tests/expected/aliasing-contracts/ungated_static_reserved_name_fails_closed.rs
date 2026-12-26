// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A static source under a name the verifier reserves (`#[no_mangle]`, `__CPROVER`): neither DFCC's
//! havoc at the harness's start nor the proof's havoc at its top-level call gives it the values a
//! caller may leave in it, so the proof fails closed and the caller stays GATED. The caller sets
//! the static to 1, where the body writes through `q`, outside its footprint: without the rule the
//! proof saw only the initial 0 and the caller verified. Miri: the read through `s` after the call
//! is undefined behavior.

#[unsafe(no_mangle)]
static mut __CPROVER_user_flag: u8 = 0;

#[cfg_attr(kani, kani::footprint(rd(static __CPROVER_user_flag), rd(q)))]
unsafe fn peek(q: *mut u8) -> u8 {
    if unsafe { __CPROVER_user_flag } == 1 {
        unsafe { *q = 9 };
    }
    unsafe { *q }
}

#[cfg(kani)]
#[kani::proof_for_contract(peek)]
#[kani::pointer_harness(1)]
fn check_peek() {
    let mut c: u8 = kani::any();
    let _ = unsafe { peek(&raw mut c) };
}

fn caller_body() {
    unsafe { __CPROVER_user_flag = 1 };
    let mut y = 0u8;
    let py = &raw mut y;
    let s: &u8 = unsafe { &*py };
    let _ = unsafe { peek(py) };
    let _v = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(peek)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
