// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// An unsizing cast of a reference to a trait object: Miri retags the reference that the cast
// writes, at the destination type, as a child of the cast reference. The destination's pointee is
// unsized; its bytes are those of the source's pointee, so the checks retag through a pointer to
// the source's pointee type, and the read through a pointer derived from the trait object is
// checked. Miri accepts the program.
use std::fmt::Debug;

#[kani::proof]
fn ok_unsize_ref_to_dyn() {
    let x: i32 = 7;
    let r: &i32 = &x;
    let d: &dyn Debug = r;
    let p = d as *const dyn Debug as *const i32;
    assert_eq!(unsafe { *p }, 7);
    assert_eq!(*r, 7);
}
