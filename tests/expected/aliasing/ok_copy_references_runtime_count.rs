// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `copy_nonoverlapping` of three references, by a count the compiler does not know: each copied
//! reference keeps its tag.
use std::hint::black_box;
use std::ptr;

#[kani::proof]
fn ok_copy_references_runtime_count() {
    let (a, b, c) = (1i32, 2i32, 3i32);
    let src: [&i32; 3] = [&a, &b, &c];
    let mut dst: [&i32; 3] = [&a, &a, &a];
    let n: usize = black_box(3);
    unsafe { ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr(), n) };
    assert!(*dst[0] == 1 && *dst[1] == 2 && *dst[2] == 3);
}
