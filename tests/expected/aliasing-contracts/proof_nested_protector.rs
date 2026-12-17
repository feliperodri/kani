// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! The protector of the inner call's reference makes the aliased call undefined behavior, which no
//! flat footprint of raw accesses describes: the proof runs the inner body and reports it.

#[kani::modifies(r2)]
unsafe fn write_then_read_inner(r2: &mut u8, p: *const u8) -> u8 {
    *r2 = 1;
    unsafe { *p }
}

#[kani::footprint(rd(r), wr(r), rd(p))]
#[kani::modifies(r)]
unsafe fn via_inner(r: *mut u8, p: *const u8) -> u8 {
    unsafe { write_then_read_inner(&mut *r, p) }
}

#[kani::proof_for_contract(via_inner)]
fn check_via_inner() {
    let mut a: u8 = kani::any();
    let pa = &raw mut a;
    unsafe { via_inner(pa, pa) };
}
