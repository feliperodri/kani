// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A function returns a pointer with a tag it created on one path (its reference argument) and
//! a tag its caller created on the other (a raw pointer argument). Whether the returned tag is
//! one of the function's own then differs between the paths that meet at the return.
//! The read through the returned pointer after its parent's write is UB on the path that
//! returns the fresh tag, which the return must therefore keep.

#[inline(never)]
fn pick(c: bool, p: *mut u8, q: &mut u8) -> *mut u8 {
    if c { q as *mut u8 } else { p }
}

#[kani::proof]
fn ub_ret_fresh_on_one_path() {
    let mut a = 0u8;
    let base = &mut a as *mut u8;
    let c: bool = kani::any();
    let r = pick(c, base, unsafe { &mut *base });
    unsafe { *base = 1 };
    let _v = unsafe { *r };
}
