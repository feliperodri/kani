// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! As `unsupported_loop_contract_ptr_array_written`, with the array of pointers written as the
//! destination of a call in each iteration.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn pick(i: u8, good: *mut u8, bad: *mut u8) -> [*mut u8; 1] {
    if i == 0 { [good] } else { [bad] }
}

#[kani::proof]
fn unsupported_loop_contract_ptr_array_call_destination() {
    let mut x: u8 = 0;
    let good: *mut u8 = std::ptr::addr_of_mut!(x);
    let shared: &u8 = unsafe { &*good };
    let bad: *mut u8 = shared as *const u8 as *mut u8;
    let mut arr: [*mut u8; 1] = [good];
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        arr = pick(i, good, bad);
        i += 1;
    }
    let v = arr[0];
    if v == good {
        unsafe { *v = 1 };
    }
}
