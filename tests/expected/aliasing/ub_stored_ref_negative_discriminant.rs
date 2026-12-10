// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// An enum with a negative discriminant stored in a local whose address is taken: the tag of its
// reference goes to shadow memory only if the variant is found active. A write through the parent
// invalidates the reference, and the write through it, read back from memory, is UB.
#[repr(i8)]
enum E<'a> {
    A(&'a mut i32) = -1,
    #[allow(dead_code)]
    B = 0,
}

#[kani::proof]
fn ub_stored_ref_negative_discriminant() {
    let mut x = 0;
    let p = &raw mut x;
    let mut e = E::A(unsafe { &mut *p });
    let pe = &raw mut e;
    unsafe { *p = 5 };
    unsafe {
        if let E::A(r) = &mut *pe {
            **r = 1;
        }
    }
}
