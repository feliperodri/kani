// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_next --cbmc-args --object-bits 12

//! The function returns a reborrow of the byte after `p`, which is lazily Reserved at `p`'s byte;
//! the protector of `r` ends after the keep.

#[kani::footprint(wr(r), rd(p.bytes[1..2]), returns(keep_mut(p)))]
#[kani::modifies(r)]
#[kani::ensures(|t: &*mut u8| *t == p.wrapping_add(1))]
unsafe fn next(r: &mut u8, p: *mut u8) -> *mut u8 {
    *r = 1;
    unsafe { &mut *p.add(1) as *mut u8 }
}

#[kani::proof_for_contract(next)]
fn check_next() {
    let mut x: [u8; 2] = kani::any();
    let mut y: u8 = kani::any();
    if kani::any() {
        let p = &raw mut x as *mut u8;
        let _ = unsafe { next(&mut *p, p) };
    } else {
        let _ = unsafe { next(&mut y, &raw mut x as *mut u8) };
    }
}
