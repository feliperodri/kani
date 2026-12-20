// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `ok_fn_ptr_ret_array_five_refs` with a write to the fifth byte through the static before
//! the caller writes through the fifth reference, which that write invalidated.

static mut A: [u8; 5] = [0; 5];

#[inline(never)]
fn mk() -> [&'static mut u8; 5] {
    unsafe {
        let p = &raw mut A as *mut u8;
        [&mut *p, &mut *p.add(1), &mut *p.add(2), &mut *p.add(3), &mut *p.add(4)]
    }
}

#[kani::proof]
fn ub_fn_ptr_ret_array_five_refs_fifth_after_write() {
    let f: fn() -> [&'static mut u8; 5] = mk;
    let s = f();
    *s[0] = 1;
    unsafe { *(&raw mut A as *mut u8).add(4) = 7 };
    *s[4] = 5;
}
