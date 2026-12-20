// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A function of its own type returns `[&'static mut u8; 5]` through a function pointer (an
//! array destination is in memory). The caller writes through the first and the fifth.

static mut A: [u8; 5] = [0; 5];

#[inline(never)]
fn mk() -> [&'static mut u8; 5] {
    unsafe {
        let p = &raw mut A as *mut u8;
        [&mut *p, &mut *p.add(1), &mut *p.add(2), &mut *p.add(3), &mut *p.add(4)]
    }
}

#[kani::proof]
fn ok_fn_ptr_ret_array_five_refs() {
    let f: fn() -> [&'static mut u8; 5] = mk;
    let s = f();
    *s[0] = 1;
    *s[4] = 5;
    assert!(*s[0] == 1 && *s[4] == 5);
}
