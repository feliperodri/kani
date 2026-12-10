// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// Evaluating `**pp` loads `pp` from memory (MIR copies `*pp` into a temporary first): a read
// through `pp`'s root, foreign to `child`, which freezes it.
#[kani::proof]
fn ub_deref_base_nested() {
    let x = 7u8;
    let inner = &x;
    let mut pp: &&u8 = &inner;
    let child: *mut &&u8 = &mut pp;
    unsafe { *child = &inner };
    let value = **pp;
    unsafe { *child = &inner };
    assert_eq!(value, 7);
}
