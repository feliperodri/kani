// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_split --cbmc-args --object-bits 12

//! The function returns its argument's own pointer (`same(r)`) and a reborrow of it that it wrote
//! through (`keep_mut(r) as Active`). The proof checks the declared permission against the
//! reborrow's node in the instance where the body's reborrow fills the watched slot `W`.

#[kani::footprint(rd(r), wr(r), returns(ret.0 = same(r)), returns(ret.1 = keep_mut(r) as Active))]
#[kani::modifies(r)]
#[kani::ensures(|res: &(*mut u8, *mut u8)| res.0 == r as *const u8 as *mut u8 && res.1 == res.0)]
fn split(r: &mut u8) -> (*mut u8, *mut u8) {
    let raw = r as *mut u8;
    let t = unsafe { &mut *raw };
    *t = 1;
    (raw, t as *mut u8)
}

#[kani::proof_for_contract(split)]
fn check_split() {
    let mut x: u8 = kani::any();
    let _ = split(&mut x);
}
