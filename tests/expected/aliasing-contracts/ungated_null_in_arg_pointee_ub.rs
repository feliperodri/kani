// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The UB twin of `ungated_null_in_arg_pointee`: the caller writes the null pointer through a raw
//! pointer while a shared reference to it is live, and then passes that reference, so the read
//! of the footprint through it is undefined behavior (Miri: UB). The stub passes its gate and
//! reports it.

#[cfg_attr(kani, kani::footprint(rd(pp)))]
unsafe fn f(pp: &*const u8) -> bool {
    pp.is_null()
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let p: *const u8 = std::ptr::null();
    let _ = unsafe { f(&p) };
}

fn caller_body() {
    let mut p: *const u8 = std::ptr::null();
    let pp = &raw mut p;
    let s: &*const u8 = unsafe { &*pp };
    unsafe { *pp = std::ptr::null() };
    let _ = unsafe { f(s) };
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
