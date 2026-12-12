// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The default-mode retags of a Global Box built from a raw pointer, with no access through the
// raw pointer afterwards: `Box::into_raw`, `Box::from_raw`, a function returning the Box, and the
// Box read and dropped. Miri accepts it.
#[inline(never)]
fn rebuild(raw: *mut i32) -> Box<i32> {
    unsafe { Box::from_raw(raw) }
}

#[kani::proof]
fn ok_box_from_raw_round_trip() {
    let b = Box::new(1i32);
    let raw = Box::into_raw(b);
    unsafe { *raw = 2 };
    let b = rebuild(raw);
    assert_eq!(*b, 2);
}
