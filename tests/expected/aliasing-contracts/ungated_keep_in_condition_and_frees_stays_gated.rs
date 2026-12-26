// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A `frees` item and a keep that only a condition's `else` branch declares: the exclusion list
//! walks both branches, so the footprint combines the two classes and the stub keeps its gate,
//! with the combination named. The proof verifies; the caller fails on the gate. Miri: no
//! undefined behavior.

#[cfg_attr(kani, kani::footprint(frees(b), if back { rd(p) } else { rd(p), returns(same(p)) }))]
#[cfg_attr(kani, kani::ensures(|q: &*mut u8| if back { q.is_null() } else { *q == p }))]
unsafe fn take(p: *mut u8, b: Box<u8>, back: bool) -> *mut u8 {
    let _v = unsafe { *p };
    drop(b);
    if back { core::ptr::null_mut() } else { p }
}

#[cfg(kani)]
#[kani::proof_for_contract(take)]
#[kani::pointer_harness(1)]
fn check_take() {
    let mut x: u8 = kani::any();
    let _ = unsafe { take(&raw mut x, Box::new(kani::any()), kani::any()) };
}

fn caller_body() {
    let mut x = 0u8;
    let p = &raw mut x;
    let q = unsafe { take(p, Box::new(1u8), false) };
    unsafe { *p = 1 };
    unsafe { *q = 2 };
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
