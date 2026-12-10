// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! A mutable reference to a slice whose length makes it larger than `isize::MAX` bytes: Miri
//! rejects creating it. The checks cannot compute the size of the place, so they must fail as
//! unsupported rather than retag zero bytes.

#[kani::proof]
fn ub_retag_invalid_slice_metadata() {
    let mut a = [0u16; 2];
    let p = a.as_mut_ptr();
    let s = core::ptr::slice_from_raw_parts_mut(p, usize::MAX);
    let _q: &mut [u16] = unsafe { &mut *s };
}
