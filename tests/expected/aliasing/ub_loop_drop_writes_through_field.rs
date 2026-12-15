// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract drops a value holding `p`, the raw parent of a reference `r` created
//! before the loop; the drop writes through `p`, which disables `r`, and the next iteration
//! reads through `r`. The glue touches no static, and the loop passes it `p` only through
//! memory: the pointer the loop stores in the value it drops. The loop runs code (the glue), so
//! that pointer is a write root of the loop, the head does not keep `r` valid, and the read in
//! the next iteration is undefined behavior.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

struct W {
    p: *mut i32,
}

impl Drop for W {
    #[inline(never)]
    fn drop(&mut self) {
        unsafe { *self.p = 9 };
    }
}

#[kani::proof]
fn ub_loop_drop_writes_through_field() {
    let mut x: i32 = 0;
    let p: *mut i32 = &mut x;
    let r: &mut i32 = unsafe { &mut *p };
    let mut i: u8 = 0;
    let mut sum: i32 = 0;
    #[kani::loop_invariant(i <= 2)]
    #[kani::loop_modifies(&i, &sum, p)]
    while i < 2 {
        sum = sum.wrapping_add(*r);
        {
            let _w = W { p };
        }
        i += 1;
    }
}
