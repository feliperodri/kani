// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --harness no_read --cbmc-args --object-bits 12

//! A false alarm of a coarse footprint: the footprint reads `q` unconditionally, the body only when
//! `b` holds. With `b` false, the program has no undefined behavior, but the stub reads through `q`
//! after the write through `c` disabled `q`'s parent `r1`, a sibling of `c`.

#[kani::footprint(wr(c), rd(q))]
#[kani::modifies(c)]
unsafe fn maybe_read_coarse(c: &mut u8, q: *const u8, b: bool) -> u8 {
    *c = 1;
    if b { unsafe { *q } } else { 0 }
}

#[kani::proof_for_contract(maybe_read_coarse)]
fn check_coarse() {
    let mut a: u8 = kani::any();
    let d: u8 = kani::any();
    unsafe { maybe_read_coarse(&mut a, &d as *const u8, kani::any()) };
}

#[kani::proof]
#[kani::stub_verified(maybe_read_coarse)]
fn no_read() {
    let mut x = 0u8;
    let p = &raw mut x;
    let r1 = unsafe { &mut *p };
    let q = r1 as *const u8;
    let _v = unsafe { maybe_read_coarse(&mut *p, q, false) };
}
