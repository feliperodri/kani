// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A recursive function whose footprint keeps a pointer fails closed in its proof; its stub at a
//! caller is the stub of any function with a keep.

#[kani::footprint(if n == 0 { returns(same(p)) } else { rd(p), wr(p), returns(keep_mut(p) as Active) })]
#[kani::requires(n <= 2)]
#[kani::modifies(p)]
#[kani::ensures(|k: &*mut u8| *k == p)]
#[kani::recursion]
unsafe fn walk_down(p: *mut u8, n: u8) -> *mut u8 {
    if n == 0 {
        p
    } else {
        let r = unsafe { &mut *p };
        *r = 1;
        unsafe { walk_down(r as *mut u8, n - 1) }
    }
}

#[kani::proof_for_contract(walk_down)]
fn check_walk_down() {
    let mut x: u8 = kani::any();
    let _ = unsafe { walk_down(&raw mut x, kani::any()) };
}
