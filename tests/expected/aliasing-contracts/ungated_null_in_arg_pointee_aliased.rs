// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The non-null twin of `ungated_null_in_arg_pointee`: the argument's pointee holds a pointer
//! into the allocation that the other argument points into. Only a null pointer is skipped: this
//! one counts, it was stored in memory before the call, and two pointers of the call reach one
//! allocation, so the stub stays gated (Miri: no UB).

#[cfg_attr(kani, kani::footprint(rd(pp), rd(q)))]
unsafe fn f(pp: &*const u8, q: *const u8) -> bool {
    *pp == q && unsafe { *q } == 7
}

#[cfg(kani)]
#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let p: *const u8 = std::ptr::null();
    let x: u8 = kani::any();
    let _ = unsafe { f(&p, &raw const x) };
}

fn caller_body() {
    let x = 7u8;
    let q = &raw const x;
    let p: *const u8 = q;
    let _ = unsafe { f(&p, q) };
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
