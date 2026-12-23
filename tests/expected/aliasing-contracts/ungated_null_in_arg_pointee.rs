// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A null pointer in an argument's pointee does not keep the stub gated: it points into no
//! allocation, so the body cannot reach memory through it, and the placement check does not count
//! it, also where the tracked object is the null object. The caller verifies (Miri: no UB).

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
    let p: *const u8 = std::ptr::null();
    let _ = unsafe { f(&p) };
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
