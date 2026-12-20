// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `ok_fn_ptr_ret_tuple_five_shared` with a write to the fifth static before the caller reads
//! through the fifth reference, which that write invalidated.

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
fn ub_fn_ptr_ret_tuple_five_shared_fifth_after_write() {
    let f: fn() -> Refs = mk;
    let t = f();
    assert!(*t.0 == 1);
    unsafe { *(&raw mut E) = 9 };
    let _v = *t.4;
}
