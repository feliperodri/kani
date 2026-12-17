// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A field source that Rust reaches through a `Deref` call (`s.r` through `ManuallyDrop`'s
//! `Deref`) is not protected by the function's entry retag, whatever the type of the pointer it
//! names: the retag does not look inside `ManuallyDrop`. The placement check counts it as an
//! unprotected source, so a caller that passes `s.r` and `q` into one byte fails closed. Without
//! that, the stub's replay misses the body's undefined behavior there (Miri: UB, "write access ...
//! is forbidden": `r`, reborrowed from `s.r`, is disabled by the write through `q`).

use std::mem::ManuallyDrop;

struct Holder<'a> {
    r: &'a mut u8,
}

#[kani::footprint(wr(s.r), wr(q))]
#[kani::modifies(s.r, q)]
unsafe fn f(mut s: ManuallyDrop<Holder>, q: *mut u8) {
    let r: &mut u8 = &mut *s.r;
    unsafe { *q = 1 };
    *r = 2;
}

#[kani::proof_for_contract(f)]
fn check_f() {
    let mut x: u8 = kani::any();
    let mut y: u8 = kani::any();
    unsafe { f(ManuallyDrop::new(Holder { r: &mut x }), &raw mut y) };
}

#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    let mut x = 0u8;
    let px = &raw mut x;
    unsafe { f(ManuallyDrop::new(Holder { r: &mut *px }), px) };
}
