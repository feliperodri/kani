// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A function of its own type, called through a function pointer, returns a struct of nine
//! `&'static mut u8`: a call passes back the tags of only the first eight pointers it
//! returns, so the ninth reference cannot be retagged at the caller's type, and the run fails
//! as unsupported at the call.

static mut A: [u8; 9] = [0; 9];

pub struct Nine {
    pub a: &'static mut u8,
    pub b: &'static mut u8,
    pub c: &'static mut u8,
    pub d: &'static mut u8,
    pub e: &'static mut u8,
    pub f: &'static mut u8,
    pub g: &'static mut u8,
    pub h: &'static mut u8,
    pub i: &'static mut u8,
}

#[inline(never)]
fn mk() -> Nine {
    unsafe {
        let p = &raw mut A as *mut u8;
        Nine {
            a: &mut *p,
            b: &mut *p.add(1),
            c: &mut *p.add(2),
            d: &mut *p.add(3),
            e: &mut *p.add(4),
            f: &mut *p.add(5),
            g: &mut *p.add(6),
            h: &mut *p.add(7),
            i: &mut *p.add(8),
        }
    }
}

#[kani::proof]
fn unsupported_fn_ptr_ret_nine_refs() {
    let f: fn() -> Nine = mk;
    let s = f();
    *s.a = 1;
    assert!(*s.a == 1);
}
