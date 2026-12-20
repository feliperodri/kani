// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `ok_fn_ptr_ret_four_raw_one_ref` with a write to the reference's byte through the first raw
//! pointer before the caller writes through the reference, which that write invalidated.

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
fn ub_fn_ptr_ret_four_raw_one_ref_after_write() {
    let f: fn() -> Mixed = mk;
    let s = f();
    unsafe { *s.a.add(4) = 7 };
    *s.e = 5;
}
