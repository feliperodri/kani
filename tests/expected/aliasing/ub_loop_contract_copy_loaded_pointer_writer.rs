// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract that calls, in its second iteration, a function that copies `p` (the
//! root tag of `a`) out of a holder with `copy_nonoverlapping` and writes `a[1]` through the copy.
//! The copy loads a pointer from memory, which makes the root tag a root of the loop: the write
//! may invalidate `r`, a shared reference to `a[1]` made before the loop, and the read through `r`
//! after the loop is undefined behavior.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

struct Holder {
    p: *mut u8,
}

#[inline(never)]
fn read(p: *const u8) -> u8 {
    unsafe { *p }
}

#[inline(never)]
fn write_through_copy(h: &Holder) {
    let mut q: *mut u8 = std::ptr::null_mut();
    unsafe {
        std::ptr::copy_nonoverlapping(&h.p as *const *mut u8, &mut q as *mut *mut u8, 1);
        *q.add(1) = 9;
    }
}

#[kani::proof]
fn ub_loop_contract_copy_loaded_pointer_writer() {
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
            write_through_copy(&h);
        }
        i += 1;
    }
    let v = *r;
    let _ = (v, s);
}
