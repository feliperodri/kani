// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A static under a name the verifier reserves (`__CPROVER`), defined by a user `macro_rules!`:
//! the program's, not Kani's, so its proof fails closed and the caller is GATED. The body writes
//! through `q`, outside its footprint, only where the static is 1, which the caller sets. Miri:
//! undefined behavior at the caller's read after the call.

macro_rules! def_static {
    ($name:ident) => {
        #[unsafe(no_mangle)]
        static mut $name: u8 = 0;
    };
}
def_static!(__CPROVER_user_macro);

#[cfg_attr(kani, kani::footprint(rd(static __CPROVER_user_macro), rd(q)))]
unsafe fn peek(q: *mut u8) -> u8 {
    if unsafe { __CPROVER_user_macro } == 1 {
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
    unsafe { __CPROVER_user_macro = 1 };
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
