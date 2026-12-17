// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness caller --cbmc-args --object-bits 12

//! The end of `r`'s protector writes `p`'s byte, a foreign write to the returned pointer's lazy
//! node there, which disables it: the write through it at that byte is undefined behavior. The stub
//! keeps before the protector ends, so it reports it.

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

#[kani::proof]
#[kani::stub_verified(next)]
fn caller() {
    let mut x = [0u8; 2];
    let p = &raw mut x as *mut u8;
    let t = unsafe { next(&mut *p, p) };
    unsafe { *t.sub(1) = 3 };
}
