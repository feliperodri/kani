// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A `same(ret...)` keep and a `frees` item in one footprint: no theorem covers the two together,
//! so the stub keeps its gate, with the combination named. The proof verifies; the caller fails on
//! the gate. Miri: no undefined behavior.

#[cfg_attr(kani, kani::footprint(rd(p), frees(b), returns(ret.0 = keep_mut(p)), returns(ret.1 = same(ret.0))))]
#[cfg_attr(kani, kani::ensures(|r: &(*mut u8, *mut u8)| r.0 == p && r.1 == p))]
unsafe fn twice(p: *mut u8, b: Box<u8>) -> (*mut u8, *mut u8) {
    drop(b);
    let k: &mut u8 = unsafe { &mut *p };
    let raw = k as *mut u8;
    (raw, raw)
}

#[cfg(kani)]
#[kani::proof_for_contract(twice)]
#[kani::pointer_harness(1)]
fn check_twice() {
    let mut x: u8 = kani::any();
    let _ = unsafe { twice(&raw mut x, Box::new(kani::any())) };
}

fn caller_body() {
    let mut x = 0u8;
    let p = &raw mut x;
    let (k, raw) = unsafe { twice(p, Box::new(1u8)) };
    unsafe { *k = 2 };
    unsafe { *raw = 1 };
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(twice)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
