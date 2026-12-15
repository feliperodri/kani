// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! As `unsupported_loop_contract_ptr_array_written`, with the array's address taken before the loop.
//! The loop contract transformation copies into the loop the storage marker of the array, declared
//! before the loop in a block numbered after the loop's head, which a raw pointer dereference's check
//! splits: the head forgets the array's tags all the same.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn unsupported_loop_contract_ptr_array_address_taken() {
    let mut x: u8 = 0;
    let good: *mut u8 = std::ptr::addr_of_mut!(x);
    let shared: &u8 = unsafe { &*good };
    let bad: *mut u8 = shared as *const u8 as *mut u8;
    let mut arr: [*mut u8; 1] = [good];
    let _parr: *const [*mut u8; 1] = std::ptr::addr_of!(arr);
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        arr[0] = if i == 0 { good } else { bad };
        i += 1;
    }
    let v = arr[0];
    if v == good {
        unsafe { *v = 1 };
    }
}
