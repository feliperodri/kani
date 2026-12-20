// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness after_stub --cbmc-args --object-bits 12

//! A false alarm after a footprint stub, with its label. The footprint writes through `p`, the body
//! only when `b` holds. With `b` false the program has no undefined behavior (Miri), but the stub's
//! write disables `s`, so the read after the call is reported, with the stub's label: Kani's proof
//! does not cover reports in or after a footprint stub, and the message says that the report may
//! be a false alarm. The harness fails, as the gate of footprint stubs does too.

#[kani::footprint(wr(p))]
#[kani::modifies(p)]
unsafe fn maybe_write(p: *mut u8, b: bool) {
    if b {
        unsafe { *p = 1 };
    }
}

#[kani::proof_for_contract(maybe_write)]
fn check_maybe_write() {
    let mut a: u8 = kani::any();
    unsafe { maybe_write(&raw mut a, kani::any()) };
}

#[kani::proof]
#[kani::stub_verified(maybe_write)]
fn after_stub() {
    let mut x = 0u8;
    let p = &raw mut x;
    let s = unsafe { &*p };
    unsafe { maybe_write(p, false) };
    let _v = *s;
}
