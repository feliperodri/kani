// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control for `ub_loop_modifies_binding_name`: the same program with the local named `moved`.
//! Miri retags the copy `let moved = r;`, the write through `raw` disables it, and the last write
//! is undefined behavior.

#[kani::proof]
fn control_ub_loop_modifies_binding_renamed() {
    let mut x: u8 = 0;
    let r: &mut u8 = &mut x;
    let raw = r as *mut u8;
    let moved = r;
    *moved = 1;
    unsafe { *raw = 2 };
    *moved = 3;
}
