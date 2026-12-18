// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! A loop's callee copies a pointer out of a holder into its own local, typed as
//! `MaybeUninit<*mut u8>`, and writes through the copy, which invalidates a reference read after
//! the loop: undefined behavior there, as in Miri. The copy loads the pointer for the callee.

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
fn w(h: &Holder) {
    let mut q: std::mem::MaybeUninit<*mut u8> = std::mem::MaybeUninit::uninit();
    unsafe {
        std::ptr::copy_nonoverlapping(
            &h.p as *const *mut u8 as *const std::mem::MaybeUninit<*mut u8>,
            &mut q as *mut std::mem::MaybeUninit<*mut u8>,
            1,
        );
        *q.assume_init().add(1) = 9;
    }
}

#[kani::proof]
fn ub_loop_contract_callee_copies_uninit_pointer_writer() {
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
