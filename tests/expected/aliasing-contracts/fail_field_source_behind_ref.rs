// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A field source behind a reference, written without `*` (`c.r` for `c: &mut Holder`): no
//! entry retag protects a pointer stored behind a reference, though its type is a `&mut`. The
//! placement check counts `c.r` as an unprotected source, so a caller that passes `c.r` and `q`
//! into one byte fails closed (Miri: UB, "write access ... is forbidden": `r`, reborrowed from
//! `c.r`, is disabled by the write through `q`); before, it was only GATED. The proof does not
//! know the tag of the pointer stored behind `c`, and fails as undecided.

struct Holder<'a> {
    r: &'a mut [u8; 2],
}

#[kani::footprint(rd(c), wr(c.r.bytes[0..1]), wr(q))]
#[kani::modifies(c.r, q)]
unsafe fn f(c: &mut Holder, q: *mut u8) {
    let r: &mut u8 = &mut c.r[0];
    unsafe { *q = 1 };
    *r = 2;
}

#[kani::proof_for_contract(f)]
fn check_f() {
    let mut x: [u8; 2] = kani::any();
    let mut y: u8 = kani::any();
    let mut h = Holder { r: &mut x };
    unsafe { f(&mut h, &raw mut y) };
}

#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    let mut x = [0u8; 2];
    let mut h = Holder { r: &mut x };
    let q = h.r as *mut [u8; 2] as *mut u8;
    unsafe { f(&mut h, q) };
}
