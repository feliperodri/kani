// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A function returns a pointer with a tag it created on one path (its reference argument) and
//! a tag its caller created on the other (a raw pointer argument). Whether the returned tag is
//! one of the function's own then differs between the paths that meet at the return.
//! Every use of the returned pointer comes before its parent's write: no UB on either path.

#[inline(never)]
fn pick(c: bool, p: *mut u8, q: &mut u8) -> *mut u8 {
    if c { q as *mut u8 } else { p }
}

#[kani::proof]
fn ok_ret_fresh_on_one_path() {
    let mut a = 0u8;
    let base = &mut a as *mut u8;
    let c: bool = kani::any();
    let r = pick(c, base, unsafe { &mut *base });
    let _v = unsafe { *r };
    unsafe { *r = 2 };
    unsafe { *base = 1 };
}
