// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract that assigns, through a raw pointer, a value whose type implements
//! `Drop`: each assignment drops the old value, and the drop writes a byte past it through a
//! pointer derived from its `&mut self`. The drop's glue gets a mutable reference to the place,
//! so the raw pointer's root counts for the whole array, not only for its pointee, and the head
//! lets the loop reach that byte.
#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

struct D(u8);

impl Drop for D {
    fn drop(&mut self) {
        unsafe { *(self as *mut D as *mut u8).add(3) = 9 }
    }
}

#[inline(never)]
fn f(p: *mut D) {
    let w = p as *mut [u8; 4];
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, w)]
    while i < 2 {
        unsafe { *p = D(i) };
        i += 1;
    }
}

#[kani::proof]
fn ok_loop_contract_raw_root_drop_reaches_past() {
    let mut arr = [0u8; 4];
    let p = arr.as_mut_ptr();
    f(p as *mut D);
    arr[3] = 1;
}
