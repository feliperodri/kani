// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A transmute between two structs that each hold two references: Miri retags the value at the
// source type and at the destination type, and the checks cannot match the source's references
// with the destination's, so the transmute fails as unsupported. Miri accepts the program.
struct A<'a> {
    x: &'a i32,
    y: &'a i32,
}

struct B<'a> {
    y: &'a i32,
    x: &'a i32,
}

#[kani::proof]
fn unsupported_transmute_two_refs() {
    let (one, two) = (1, 2);
    let a = A { x: &one, y: &two };
    let b: B = unsafe { std::mem::transmute(a) };
    assert_eq!(*b.x + *b.y, 3);
}
