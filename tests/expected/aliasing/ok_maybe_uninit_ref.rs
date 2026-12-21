// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A reference wrapped in `MaybeUninit` and read back through `as_ptr` keeps its tag: the union's
//! one field with bytes holds it, as a struct's field would.
use std::mem::MaybeUninit;

#[kani::proof]
fn ok_maybe_uninit_ref() {
    let x = 7u8;
    let m: MaybeUninit<&u8> = MaybeUninit::new(&x);
    let v = unsafe { **m.as_ptr() };
    assert!(v == 7);
}
