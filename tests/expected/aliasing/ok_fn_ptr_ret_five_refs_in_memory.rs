// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `ok_fn_ptr_ret_five_refs` with the destination in memory (its address is taken): the
//! returned tags are stored in shadow memory.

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
fn ok_fn_ptr_ret_five_refs_in_memory() {
    let f: fn() -> Five = mk;
    let mut s = f();
    let ps = &raw mut s;
    unsafe { *(*ps).a = 1 };
    unsafe { *(*ps).e = 5 };
    assert!(unsafe { *(*ps).a == 1 && *(*ps).e == 5 });
}
