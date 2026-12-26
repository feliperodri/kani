// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A static whose name ends with `_STATE`, like the state of Kani's checks, is still the program's:
//! the havoc of the statics excludes the checks' state by marker, never by name, so the proof sees
//! every value of `FLAG_STATE` (the harness's 0 too), reaches the write through `p` where it is 1
//! and fails, and the caller is GATED. Miri: undefined behavior at the caller's read through the
//! shared reference after the call.

static mut FLAG_STATE: u8 = 0;

#[cfg_attr(kani, kani::footprint(rd(static FLAG_STATE), rd(p)))]
#[cfg_attr(kani, kani::modifies(p))]
unsafe fn f(p: *mut u8) {
    if unsafe { FLAG_STATE } == 1 {
        unsafe { *p = 7 }
    } else {
        let _ = unsafe { *p };
    }
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    unsafe { FLAG_STATE = 0 };
    let mut a: u8 = kani::any();
    unsafe { f(&raw mut a) }
}

fn caller_body() {
    unsafe { FLAG_STATE = 1 };
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    unsafe { f(px) };
    let _v = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
