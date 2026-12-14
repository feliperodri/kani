// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! `black_box` returns its argument, with its tag: a write through the parent `p` disables the
//! returned reference, and the write through it after that is UB.

#[kani::proof]
fn ub_black_box_stale_ref() {
    let mut v = 0u8;
    let p = &mut v as *mut u8;
    let r = std::hint::black_box(unsafe { &mut *p });
    unsafe { *p = 1 };
    *r = 2;
}
