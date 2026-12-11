// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! `black_box` returns its argument, with its tag.

#[kani::proof]
fn ok_black_box_ref() {
    let mut v = 5u8;
    let r = std::hint::black_box(&mut v);
    *r = 6;
    assert!(v == 6);
}
