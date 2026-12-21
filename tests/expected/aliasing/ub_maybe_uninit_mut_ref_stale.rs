// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A mutable reference wrapped in `MaybeUninit`, disabled by a write through its parent before it
//! is read back: the write through it is undefined behavior.
use std::mem::MaybeUninit;

#[kani::proof]
fn ub_maybe_uninit_mut_ref_stale() {
    let mut x = 7u8;
    let base = &raw mut x;
    let mut m: MaybeUninit<&mut u8> = MaybeUninit::new(unsafe { &mut *base });
    unsafe {
        *base = 1;
        **m.as_mut_ptr() = 2;
    }
}
