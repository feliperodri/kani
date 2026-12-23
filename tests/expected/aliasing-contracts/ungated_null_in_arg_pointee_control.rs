// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! The control of `ungated_null_in_arg_pointee`: the argument's pointee holds a pointer to a
//! local, which the body could load and access through. The caller stored that pointer in memory
//! before the call, so the stub stays gated (Miri: no UB).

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
    let x = 7u8;
    let p: *const u8 = &raw const x;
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
