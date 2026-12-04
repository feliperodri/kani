// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The stored enum of `ub_stored_ref_negative_discriminant` without the conflicting write first: the
// reference's tag must be found in shadow memory, so the checks know it and do not fail.
#[repr(i8)]
enum E<'a> {
    A(&'a mut i32) = -1,
    #[allow(dead_code)]
    B = 0,
}

#[kani::proof]
fn ok_stored_ref_negative_discriminant() {
    let mut x = 0;
    let p = &raw mut x;
    let mut e = E::A(unsafe { &mut *p });
    let pe = &raw mut e;
    unsafe {
        if let E::A(r) = &mut *pe {
            **r = 1;
        }
    }
    unsafe { *p = 5 };
    assert!(x == 5);
}
