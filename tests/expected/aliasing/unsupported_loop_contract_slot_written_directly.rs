// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! As `unsupported_loop_contract_slot_storage_marker`, without the raw pointer dereference before
//! the local's declaration.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]
#[kani::proof]
fn unsupported_loop_contract_slot_written_directly() {
    let mut x: u8 = 0;
    let bad: *mut u8 = &x as *const u8 as *mut u8;
    let good: *mut u8 = std::ptr::addr_of_mut!(x);
    let mut slot: *mut u8 = good;
    let ps: *mut *mut u8 = std::ptr::addr_of_mut!(slot);
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    while i < 2 {
        if i == 1 {
            slot = bad;
        }
        i += 1;
    }
    let v = unsafe { *ps };
    if v == good {
        unsafe { *v = 1 };
    }
}
