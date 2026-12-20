// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! `unsupported_fn_ptr_ret_nine_refs` with an array of nine references, a destination in
//! memory: the same failure, at the call.

static mut A: [u8; 9] = [0; 9];

#[inline(never)]
fn mk() -> [&'static mut u8; 9] {
    unsafe {
        let p = &raw mut A as *mut u8;
        [
            &mut *p,
            &mut *p.add(1),
            &mut *p.add(2),
            &mut *p.add(3),
            &mut *p.add(4),
            &mut *p.add(5),
            &mut *p.add(6),
            &mut *p.add(7),
            &mut *p.add(8),
        ]
    }
}

#[kani::proof]
fn unsupported_fn_ptr_ret_nine_refs_in_memory() {
    let f: fn() -> [&'static mut u8; 9] = mk;
    let s = f();
    *s[0] = 1;
    assert!(*s[0] == 1);
}
