// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract drops a value without pointers whose `Drop` impl writes a static,
//! which a reference created before the loop points to: the drop glue's write disables the
//! reference, and the next iteration reads through it.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

static mut S: i32 = 0;

struct Guard(u8);

impl Drop for Guard {
    #[inline(never)]
    fn drop(&mut self) {
        unsafe { S = self.0 as i32 };
    }
}

#[kani::proof]
fn ub_loop_drop_writes_static() {
    let ps: *mut i32 = &raw mut S;
    let r: &mut i32 = unsafe { &mut *ps };
    let mut i: u8 = 0;
    let mut sum: i32 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &sum, ps)]
    while i < 2 {
        sum = sum.wrapping_add(*r);
        {
            let _g = Guard(i);
        }
        i += 1;
    }
}
