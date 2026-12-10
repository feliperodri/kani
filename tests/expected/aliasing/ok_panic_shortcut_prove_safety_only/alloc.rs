// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z unstable-options --prove-safety-only

//! The control of `panic_shortcut_prove_safety_only_ub`: the write goes through a pointer derived
//! from a mutable reference, which Tree Borrows allows, and `--prove-safety-only` assumes that the
//! panic does not occur.

fn boom(p: *mut u8) -> ! {
    unsafe { *p = 1 };
    core::panic!()
}

#[kani::proof]
fn ok_panic_shortcut_prove_safety_only() {
    let mut x = 0u8;
    boom(&mut x as *mut u8)
}
