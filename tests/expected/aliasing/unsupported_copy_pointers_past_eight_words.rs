// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A copy of 9 references keeps the tags of the first 8 words only: the access through the ninth
//! copied reference fails as unsupported (no undefined behavior under Miri), while the first one
//! is checked.
use std::hint::black_box;
use std::ptr;

#[kani::proof]
fn unsupported_copy_pointers_past_eight_words() {
    let v = [10i32, 11, 12, 13, 14, 15, 16, 17, 18];
    let src: [&i32; 9] = [&v[0], &v[1], &v[2], &v[3], &v[4], &v[5], &v[6], &v[7], &v[8]];
    let mut dst: [&i32; 9] = [&v[0]; 9];
    let n: usize = black_box(9);
    unsafe { ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr(), n) };
    assert!(*dst[0] == 10);
    assert!(*dst[8] == 18);
}
