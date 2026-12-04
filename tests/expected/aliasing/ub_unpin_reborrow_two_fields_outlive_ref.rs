// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

#![feature(negative_impls)]

// Two reborrows of `!Unpin` fields hold `r`'s tag after `r`'s storage ends. The write through
// the first after a foreign write to its field must fail; the second's earlier write is fine.
// From the S7 review (REVIEW-SOUND-S7-tb1/a3, a6_two_kids).
struct P {
    v: u8,
}
impl !Unpin for P {}
struct Two {
    a: P,
    b: P,
}
impl Unpin for Two {}

#[inline(never)]
fn id(x: u8) -> u8 {
    let r = &x;
    *r
}

#[kani::proof]
fn ub_unpin_reborrow_two_fields_outlive_ref() {
    let mut two = Two { a: P { v: 0 }, b: P { v: 0 } };
    let raw = &raw mut two;
    let sa: &mut P;
    let sb: &mut P;
    {
        let r: &mut Two = unsafe { &mut *raw };
        sa = &mut r.a;
        sb = &mut r.b;
    }
    sb.v = 3;
    let _ = id(0);
    unsafe { (*raw).a.v = 5 };
    let mut y = 0u8;
    let q = &mut y;
    *q = 1;
    sa.v = 1;
}
