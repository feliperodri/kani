// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! `ungated_static_reserved_name_twin_fails_closed` with a static of an ordinary name: the proof's
//! havoc gives it every value, the footprint is right for each, and the caller, which leaves the
//! static 0, verifies. Miri: no undefined behavior.

static mut USER_FLAG: u8 = 0;

#[cfg_attr(kani, kani::footprint(rd(static USER_FLAG), if unsafe { USER_FLAG } == 1 { wr(q) } else { rd(q) }))]
#[cfg_attr(kani, kani::modifies(q))]
unsafe fn peek(q: *mut u8) -> u8 {
    if unsafe { USER_FLAG } == 1 {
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
    unsafe { USER_FLAG = 0 };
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
