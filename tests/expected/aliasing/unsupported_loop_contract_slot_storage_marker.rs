// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract that writes, directly, a pointer local whose address is taken, declared
//! after a raw pointer dereference, so that the loop contract transformation copies its storage
//! marker into the loop. The second iteration stores a pointer derived from a shared reference, which
//! the code after the loop reads through the local's address and writes through: undefined behavior.
//! The head forgets the local's tags, so the write cannot be checked.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]
#[kani::proof]
fn unsupported_loop_contract_slot_storage_marker() {
    let mut x: u8 = 0;
    let good: *mut u8 = std::ptr::addr_of_mut!(x);
    let bad: *mut u8 = unsafe { &*good } as *const u8 as *mut u8;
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
