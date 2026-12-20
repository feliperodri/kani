// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A function of its own type, called through a function pointer, returns a struct of five
//! `&'static mut u8`: the call passes back the tags of all five, which the caller retags at its
//! type. The caller writes through the first and the fifth.

static mut A: [u8; 5] = [0; 5];

pub struct Five {
    pub a: &'static mut u8,
    pub b: &'static mut u8,
    pub c: &'static mut u8,
    pub d: &'static mut u8,
    pub e: &'static mut u8,
}

#[inline(never)]
fn mk() -> Five {
    unsafe {
        let p = &raw mut A as *mut u8;
        Five {
            a: &mut *p,
            b: &mut *p.add(1),
            c: &mut *p.add(2),
            d: &mut *p.add(3),
            e: &mut *p.add(4),
        }
    }
}

#[kani::proof]
fn ok_fn_ptr_ret_five_refs() {
    let f: fn() -> Five = mk;
    let s = f();
    *s.a = 1;
    *s.e = 5;
    assert!(*s.a == 1 && *s.e == 5);
}
