// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! On the reborrow's branch, the write through `p` disables it.

#[kani::footprint(if fresh { rd(p), returns(keep_mut(p)) } else { returns(same(p)) })]
#[kani::ensures(|q: &*mut u8| *q == p)]
unsafe fn maybe_child(p: *mut u8, fresh: bool) -> *mut u8 {
    if fresh { unsafe { &mut *p as *mut u8 } } else { p }
}

#[kani::proof_for_contract(maybe_child)]
fn check_maybe_child() {
    let mut x: u8 = kani::any();
    let _ = unsafe { maybe_child(&raw mut x, kani::any()) };
}

#[kani::proof]
#[kani::stub_verified(maybe_child)]
fn caller() {
    let mut x = 0u8;
    let p = &raw mut x;
    let q = unsafe { maybe_child(p, true) };
    unsafe { *p = 1 };
    unsafe { *q = 2 };
}
