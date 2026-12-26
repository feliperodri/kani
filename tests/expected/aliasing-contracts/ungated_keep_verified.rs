// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A keep out of the gate: `returns(keep_mut(p))`, the kept pointer a new borrow of `p`. The caller writes through the result, then through `p`: the stub passes its gate and the caller verifies. Miri: no undefined behavior.

#[cfg_attr(kani, kani::footprint(returns(keep_mut(p))))]
#[cfg_attr(kani, kani::ensures(|q: &*mut u8| *q == p))]
unsafe fn id(p: *mut u8) -> *mut u8 {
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
