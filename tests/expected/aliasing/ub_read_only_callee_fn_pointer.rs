// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A function that calls through a function pointer, which writes the memory its shared reference
//! argument covers: the write breaks the reference's protector. A call through a pointer runs code
//! the check cannot see, so the function keeps its entry tags and protectors.

fn write_one(b: *mut i32) {
    unsafe { *b = 1 };
}

#[inline(never)]
fn via_pointer(a: &i32, f: fn(*mut i32), b: *mut i32) -> i32 {
    f(b);
    *a
}

#[kani::proof]
fn ub_read_only_callee_fn_pointer() {
    let mut x = 0;
    let p = &raw mut x;
    let a = unsafe { &*p };
    let _ = via_pointer(a, write_one, p);
}
