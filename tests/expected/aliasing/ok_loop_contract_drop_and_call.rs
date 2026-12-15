// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! A loop with a contract that drops a value whose glue writes through a pointer the iteration
//! stored in it, and that calls a function it passes a pointer to. The glue's write disables a
//! reference created before the loop, which is not used again. The loop runs code, so the
//! pointer it stores is a write root: the head lets the reference's permission go, and the
//! check where each iteration ends accepts the glue's write.
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

struct W {
    p: *mut i32,
}

impl Drop for W {
    #[inline(never)]
    fn drop(&mut self) {
        unsafe { *self.p = 9 };
    }
}

#[inline(never)]
fn touch(v: &u8) -> u8 {
    *v
}

#[cfg_attr(kani, kani::proof)]
fn ok_loop_contract_drop_and_call() {
    let mut x: i32 = 0;
    let p: *mut i32 = &raw mut x;
    let r: &mut i32 = unsafe { &mut *p };
    *r = 1;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= 2))]
    #[cfg_attr(kani, kani::loop_modifies(&i, p))]
    while i < 2 {
        {
            let _w = W { p };
        }
        i = touch(&i) + 1;
    }
    unsafe { *p = 2 };
}
