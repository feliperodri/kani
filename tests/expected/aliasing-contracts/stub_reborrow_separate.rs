// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness separate_call --cbmc-args --object-bits 12

#[kani::footprint(rd(r), wr(r), rd(p))]
#[kani::modifies(r)]
unsafe fn via_reborrow(r: &mut u8, p: *const u8) -> u8 {
    let s = &mut *r;
    *s = 1;
    unsafe { *p }
}

// A harness without undefined behavior: separate allocations (with `p` into `*r`, the call is
// undefined behavior, which the proof reports in the harness's own execution).
#[kani::proof_for_contract(via_reborrow)]
fn check_via_reborrow() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    unsafe { via_reborrow(&mut a, &b as *const u8) };
}

#[kani::proof]
#[kani::stub_verified(via_reborrow)]
fn separate_call() {
    let mut x = 0u8;
    let y = 2u8;
    let _v = unsafe { via_reborrow(&mut x, &y as *const u8) };
    let _w = x;
}
