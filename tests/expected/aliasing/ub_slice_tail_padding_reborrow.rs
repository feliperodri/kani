// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! The cells of a shared reference to a struct whose tail is a slice of cells end where the
//! slice's last element ends: the struct's trailing padding after them is frozen, as Miri finds it
//! (`visit_freeze_sensitive`: "the part between the end_ptr and the end of the place is also
//! frozen"). A write through another pointer to the padding disables the reference there, and a
//! reborrow, which reads the frozen bytes, is undefined behavior. Miri (Tree Borrows): UB, the
//! reborrow at offset 7 is forbidden, the tag "transitioned to Disabled due to a foreign write
//! access at offsets [0x7..0x8]".
use std::cell::Cell;

#[repr(C)]
struct H {
    len: u32,
    data: [Cell<u8>],
}

/// `n` elements of `H` over the buffer at `p`.
fn h_at(p: *mut u8, n: usize) -> *const H {
    std::ptr::slice_from_raw_parts_mut(p, n) as *const H
}

#[kani::proof]
fn ub_slice_tail_padding_reborrow() {
    let mut buf = [0u32; 2];
    let p = &raw mut buf as *mut u8;
    // Three elements: the value is 8 bytes, its cells 4..7, its trailing padding byte 7.
    let h: &H = unsafe { &*h_at(p, 3) };
    assert!(std::mem::size_of_val(h) == 8);
    unsafe { *p.add(7) = 1 };
    let h2: &H = &*h;
    std::hint::black_box(h2.len);
}
