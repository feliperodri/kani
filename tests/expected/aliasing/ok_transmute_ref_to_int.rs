// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A transmute of references into integers: Miri retags the value at the source type, a read
// through each reference, and the validation at the destination type strips the new tags. The
// checks perform the reads and create no tag. Miri accepts the program.
#[kani::proof]
fn ok_transmute_ref_to_int() {
    let r = &mut 42;
    let addr = r as *mut i32 as usize;
    let i: usize = unsafe { std::mem::transmute(r) };
    assert_eq!(i, addr);
    let (a, b) = (1u8, 2u8);
    let pair: [usize; 2] = unsafe { std::mem::transmute((&a, &b)) };
    assert_eq!(pair[0], &a as *const u8 as usize);
    assert_eq!(a + b, 3);
}
