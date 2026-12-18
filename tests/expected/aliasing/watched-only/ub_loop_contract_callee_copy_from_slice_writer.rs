// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12

//! As `ub_loop_contract_copy_loaded_pointer_writer`, with `copy_from_slice` into a local array of
//! the callee, and a modifies clause: undefined behavior at the read after the loop, as in Miri.
//! `copy_from_slice` copies through `as_mut_ptr` of what it is passed, the callee's own array.
//!
//! Watched-tag monitor only: under the tag-table monitor, CBMC's loop contract instrumentation
//! of this harness needs more memory than the suite gives it.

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
    let mut buf: [*mut u8; 1] = [std::ptr::null_mut()];
    let src: &[*mut u8] = std::slice::from_ref(&h.p);
    buf.copy_from_slice(src);
    unsafe {
        *buf[0] = 9;
    }
}

#[kani::proof]
fn ub_loop_contract_callee_copy_from_slice_writer() {
    let mut a: [u8; 2] = [1, 2];
    let p: *mut u8 = &raw mut a as *mut u8;
    let r: &u8 = unsafe { &*p };
    let h = Holder { p };
    let mut i: u8 = 0;
    let mut s: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &s, &a)]
    while i < 2 {
        s = s.wrapping_add(read(p));
        if i == 1 {
            w(&h);
        }
        i += 1;
    }
    let v = *r;
}
