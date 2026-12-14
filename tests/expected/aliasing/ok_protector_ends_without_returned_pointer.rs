// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! Functions that take a `&mut` argument, protected while they run, and return no pointer: one
//! returns a `u32`, the other nothing. Once each returns, its protector has ended, so the writes
//! through the parent raw pointer that follow are allowed. The watched-tag monitor calls no
//! return model for such functions; their protector ends must stay.

fn count(r: &mut u32) -> u32 {
    *r += 1;
    *r
}

fn reset(r: &mut u32) {
    *r = 0;
}

#[kani::proof]
fn ok_protector_ends_without_returned_pointer() {
    let mut x = 0u32;
    let p = &raw mut x;
    let n = count(unsafe { &mut *p });
    unsafe { *p = n + 1 };
    reset(unsafe { &mut *p });
    unsafe { *p += 1 };
    assert!(x == 1);
}
