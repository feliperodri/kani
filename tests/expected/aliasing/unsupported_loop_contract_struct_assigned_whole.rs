// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! As `unsupported_loop_contract_ptr_array_written`, with a whole struct that holds the array of
//! pointers assigned directly.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]
#[derive(Clone, Copy)]
struct S {
    ps: [*mut u8; 1],
}
#[kani::proof]
fn unsupported_loop_contract_struct_assigned_whole() {
    let mut x: u8 = 0;
    let good: *mut u8 = std::ptr::addr_of_mut!(x);
    let bad: *mut u8 = unsafe { &*good } as *const u8 as *mut u8;
    let mut s = S { ps: [good] };
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        if i == 1 {
            s = S { ps: [bad] };
        }
        i += 1;
    }
    let v = s.ps[0];
    if v == good {
        unsafe { *v = 1 };
    }
}
