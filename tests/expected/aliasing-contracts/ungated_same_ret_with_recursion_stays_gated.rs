// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A `same(ret...)` keep with recursion: the ungated mode keeps the stub's gate, since no stub
//! theorem covers the two together. Without the recursion, the caller verifies
//! (`ungated_keep_same_ret_verified`). Miri: no undefined behavior.

#[cfg_attr(kani, kani::footprint(rd(p), returns(ret.0 = keep_mut(p)), returns(ret.1 = same(ret.0))))]
#[cfg_attr(kani, kani::requires(n <= 1))]
#[cfg_attr(kani, kani::ensures(|r: &(*mut u8, *mut u8)| r.0 == p && r.1 == p))]
#[cfg_attr(kani, kani::recursion)]
unsafe fn twice(p: *mut u8, n: u8) -> (*mut u8, *mut u8) {
    if n > 0 {
        return unsafe { twice(p, n - 1) };
    }
    let k: &mut u8 = unsafe { &mut *p };
    let raw = k as *mut u8;
    (k as *mut u8, raw)
}

#[cfg(kani)]
#[kani::proof_for_contract(twice)]
#[kani::pointer_harness(1)]
fn check_twice() {
    let mut x: u8 = kani::any();
    let _ = unsafe { twice(&raw mut x, kani::any()) };
}

fn caller_body() {
    let mut x = 0u8;
    let p = &raw mut x;
    let (k, raw) = unsafe { twice(p, 1) };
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
