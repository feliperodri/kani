// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Four raw pointers, then one `&'static mut u8`, returned through a function pointer of the
//! function's own type: the reference is the fifth pointer. The caller writes through the
//! first raw pointer and the reference.

static mut A: [u8; 5] = [0; 5];

pub struct Mixed {
    pub a: *mut u8,
    pub b: *mut u8,
    pub c: *mut u8,
    pub d: *mut u8,
    pub e: &'static mut u8,
}

#[inline(never)]
fn mk() -> Mixed {
    unsafe {
        let p = &raw mut A as *mut u8;
        Mixed { a: p, b: p.add(1), c: p.add(2), d: p.add(3), e: &mut *p.add(4) }
    }
}

#[kani::proof]
fn ok_fn_ptr_ret_four_raw_one_ref() {
    let f: fn() -> Mixed = mk;
    let s = f();
    unsafe { *s.a = 1 };
    *s.e = 5;
    assert!(unsafe { *s.a } == 1 && *s.e == 5);
}
