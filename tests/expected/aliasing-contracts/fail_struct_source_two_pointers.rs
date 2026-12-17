// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A source that holds several pointers would silently mean the first one: it fails.

struct Pair {
    a: *mut u8,
    b: *mut u8,
}

#[kani::footprint(wr(s))]
#[kani::requires(true)]
unsafe fn write_first(s: Pair) {
    unsafe { *s.a = 1 };
}

#[kani::proof_for_contract(write_first)]
fn check_write_first() {
    let mut x: u8 = kani::any();
    let mut y: u8 = kani::any();
    unsafe { write_first(Pair { a: &raw mut x, b: &raw mut y }) };
}
