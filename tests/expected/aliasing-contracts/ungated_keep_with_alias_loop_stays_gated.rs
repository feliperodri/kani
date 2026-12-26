// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options -Z loop-contracts --cbmc-args --object-bits 12

//! A keep (`returns(keep_mut(p))`) with a loop with a contract whose invariant has a `kani::alias`
//! predicate: the ungated mode keeps the stub's gate, since no stub theorem covers the two
//! together. Without the loop, the caller verifies (`ungated_keep_verified`). Miri: no undefined
//! behavior.

#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

#[cfg_attr(kani, kani::footprint(rd(p), returns(keep_mut(p))))]
#[cfg_attr(kani, kani::ensures(|q: &*mut u8| *q == p))]
unsafe fn id(p: *mut u8) -> *mut u8 {
    let r = unsafe { &*p };
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= 2 && kani::alias::usable_rd(&r)))]
    #[cfg_attr(kani, kani::loop_modifies(&i))]
    while i < 2 {
        i += 1;
    }
    let _v = *r;
    p
}

#[cfg(kani)]
#[kani::proof_for_contract(id)]
#[kani::pointer_harness(1)]
fn check_id() {
    let mut x: u8 = kani::any();
    let _ = unsafe { id(&raw mut x) };
}

fn caller_body() {
    let mut x = 0u8;
    let p = &raw mut x;
    let q = unsafe { id(p) };
    unsafe { *q = 2 };
    unsafe { *p = 1 };
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(id)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
