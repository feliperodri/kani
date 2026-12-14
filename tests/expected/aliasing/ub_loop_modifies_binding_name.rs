// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A local of the program named `kani_loop_modifies`, the name of the binding that the
//! loop-contract macro makes for a loop modifies clause, whose retags the checks skip. Miri retags
//! the copy `let kani_loop_modifies = r;` (a new child of `r`), so the write through `raw` disables
//! it and the last write is undefined behavior. The checks must recognize the macro's binding by
//! where it comes from, not by its name.

#[kani::proof]
fn ub_loop_modifies_binding_name() {
    let mut x: u8 = 0;
    let r: &mut u8 = &mut x;
    let raw = r as *mut u8;
    let kani_loop_modifies = r;
    *kani_loop_modifies = 1;
    unsafe { *raw = 2 };
    *kani_loop_modifies = 3;
}
