// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A `frees` item and a new borrow kept (`keep_mut`) in one footprint, with no `same(...)` keep
//! and no static: a pair outside the allowlist of the combinations, so the stub keeps its gate,
//! with the combination named. The proof verifies; the caller fails on the gate. Miri: no
//! undefined behavior.

#[cfg_attr(kani, kani::footprint(rd(p), frees(b), returns(keep_mut(p))))]
#[cfg_attr(kani, kani::ensures(|q: &*mut u8| *q == p))]
unsafe fn take(p: *mut u8, b: Box<u8>) -> *mut u8 {
    let _v = unsafe { *p };
    drop(b);
    p
}

#[cfg(kani)]
#[kani::proof_for_contract(take)]
#[kani::pointer_harness(1)]
fn check_take() {
    let mut x: u8 = kani::any();
    let _ = unsafe { take(&raw mut x, Box::new(kani::any())) };
}

fn caller_body() {
    let mut x = 0u8;
    let p = &raw mut x;
    let q = unsafe { take(p, Box::new(1u8)) };
    unsafe { *q = 2 };
    unsafe { *p = 1 };
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(take)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
