// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! An `extern` static whose `#[link_name]` is a name the verifier reserves (`__CPROVER`): no
//! havoc gives it the values a caller may leave in it (the harness sets it to 0), so its proof
//! fails closed, from the record of the statics codegen made a symbol for, and the caller is
//! GATED. The body writes through `q`, outside its footprint, only where the static is 1, which
//! the caller sets. Miri cannot run it (the static has no definition); with the static defined
//! (`ungated_static_reserved_name_fails_closed`) Miri reports undefined behavior.

unsafe extern "C" {
    #[link_name = "__CPROVER_user_extern"]
    static mut USER_EXTERN: u8;
}

#[cfg_attr(kani, kani::footprint(rd(static USER_EXTERN), rd(q)))]
unsafe fn peek(q: *mut u8) -> u8 {
    if unsafe { USER_EXTERN } == 1 {
        unsafe { *q = 9 };
    }
    unsafe { *q }
}

#[cfg(kani)]
#[kani::proof_for_contract(peek)]
#[kani::pointer_harness(1)]
fn check_peek() {
    unsafe { USER_EXTERN = 0 };
    let mut c: u8 = kani::any();
    let _ = unsafe { peek(&raw mut c) };
}

fn caller_body() {
    unsafe { USER_EXTERN = 1 };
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
