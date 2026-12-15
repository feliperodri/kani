// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! As `unsupported_loop_contract_ptr_array_written`, with the array of pointers an argument of the
//! function with the loop, which returns it to the caller, who writes through the stored pointer.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[inline(never)]
fn fill(mut arr: [*mut u8; 1], good: *mut u8, bad: *mut u8) -> [*mut u8; 1] {
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        if i == 1 {
            arr[0] = bad;
        } else {
            arr[0] = good;
        }
        i += 1;
    }
    arr
}

#[kani::proof]
fn unsupported_loop_contract_ptr_array_argument() {
    let mut x: u8 = 0;
    let good: *mut u8 = std::ptr::addr_of_mut!(x);
    let shared: &u8 = unsafe { &*good };
    let bad: *mut u8 = shared as *const u8 as *mut u8;
    let arr = fill([good], good, bad);
    let v = arr[0];
    if v == good {
        unsafe { *v = 1 };
    }
}
