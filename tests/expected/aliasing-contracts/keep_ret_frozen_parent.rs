// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness check_child --cbmc-args --object-bits 12

//! The returned reborrow `t` is a child of a reborrow `m` that the function wrote through and then
//! froze with a read through its argument: in the instance where `W` holds `m`, the declared node
//! must be at or below Frozen.

#[kani::footprint(rd(r), wr(r), rd(r), returns(keep_mut(r) as Frozen))]
#[kani::modifies(r)]
#[kani::ensures(|t: &*mut u8| *t == r as *const u8 as *mut u8)]
fn child(r: &mut u8) -> *mut u8 {
    let rp = r as *mut u8;
    let m = unsafe { &mut *rp };
    *m = 1;
    let t = unsafe { &mut *(m as *mut u8) };
    let _s = unsafe { &*rp };
    t as *mut u8
}

#[kani::proof_for_contract(child)]
fn check_child() {
    let mut x: u8 = kani::any();
    let _ = child(&mut x);
}
