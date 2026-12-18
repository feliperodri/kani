// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! As `ub_loop_contract_copy_loaded_pointer_writer`, with the copy one call deeper, into an
//! out-parameter that the loop's callee passes from its own frame: undefined behavior at the read
//! after the loop, as in Miri.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]
#![allow(unused)]

struct Holder {
    p: *mut u8,
}

#[inline(never)]
fn read(p: *const u8) -> u8 {
    unsafe { *p }
}

#[inline(never)]
fn take(h: &Holder, out: &mut *mut u8) {
    unsafe { std::ptr::copy_nonoverlapping(&h.p as *const *mut u8, out as *mut *mut u8, 1) }
}

#[inline(never)]
fn w(h: &Holder) {
    let mut q: *mut u8 = std::ptr::null_mut();
    take(h, &mut q);
    unsafe {
        *q.add(1) = 9;
    }
}

#[kani::proof]
fn ub_loop_contract_nested_callee_copy_writer() {
    let mut a: [u8; 2] = [1, 2];
    let p: *mut u8 = &raw mut a as *mut u8;
    let r: &u8 = unsafe { &*p.add(1) };
    let h = Holder { p };
    let mut i: u8 = 0;
    let mut s: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        s = s.wrapping_add(read(p));
        if i == 1 {
            w(&h);
        }
        i += 1;
    }
    let v = *r;
}
