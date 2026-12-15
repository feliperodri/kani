// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! As `unsupported_loop_contract_ptr_array_written`, with the array of pointers in a struct whose
//! other field the loop also writes.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

struct S {
    ps: [*mut u8; 2],
    k: u8,
}

#[kani::proof]
fn unsupported_loop_contract_struct_ptr_array_written() {
    let mut x: u8 = 0;
    let good: *mut u8 = std::ptr::addr_of_mut!(x);
    let shared: &u8 = unsafe { &*good };
    let bad: *mut u8 = shared as *const u8 as *mut u8;
    let mut s = S { ps: [good, good], k: 0 };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        s.k = i;
        if i == 1 {
            s.ps[1] = bad;
        }
        i += 1;
    }
    let v = s.ps[1];
    if v == good {
        unsafe { *v = 1 };
    }
}
