// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A tuple of five shared references to five statics, returned through a function pointer of
//! the function's own type. The caller reads through the first and the fifth.

static mut A: u8 = 1;
static mut B: u8 = 2;
static mut C: u8 = 3;
static mut D: u8 = 4;
static mut E: u8 = 5;

type Refs = (&'static u8, &'static u8, &'static u8, &'static u8, &'static u8);

#[inline(never)]
fn mk() -> Refs {
    unsafe { (&*&raw const A, &*&raw const B, &*&raw const C, &*&raw const D, &*&raw const E) }
}

#[kani::proof]
fn ok_fn_ptr_ret_tuple_five_shared() {
    let f: fn() -> Refs = mk;
    let t = f();
    assert!(*t.0 == 1 && *t.4 == 5);
}
