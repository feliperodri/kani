// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract that writes, directly, an array of pointers whose address is never taken:
//! it is in memory only because it holds pointers in an array, so its writes are no accesses. The
//! second iteration stores a pointer derived from a shared reference, and the code after the loop
//! writes through the stored pointer, which is undefined behavior. CBMC havocs the array at the
//! head, which therefore forgets the tags stored in it: the write cannot be checked.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

#[kani::proof]
fn unsupported_loop_contract_ptr_array_written() {
    let mut x: u8 = 0;
    let good: *mut u8 = std::ptr::addr_of_mut!(x);
    let shared: &u8 = unsafe { &*good };
    let bad: *mut u8 = shared as *const u8 as *mut u8;
    let mut arr: [*mut u8; 1] = [good];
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
