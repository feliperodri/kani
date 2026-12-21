// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A `Vec` of references that grows past its capacity (the second push, from a capacity of one)
//! moves them with `realloc`: each one keeps its tag.
#[kani::proof]
fn ok_vec_of_references_grows() {
    let (a, b) = (1u32, 2u32);
    let mut refs: Vec<&u32> = Vec::with_capacity(1);
    refs.push(&a);
    refs.push(&b);
    assert!(refs.capacity() > 1);
    assert!(*refs[0] == 1 && *refs[1] == 2);
}
