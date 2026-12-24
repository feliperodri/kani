// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z loop-contracts

//! The form of `loop-contract-macro-exits` that only the compiler's check of the clauses' regions
//! reports: a call that does not return and that Kani does not report as a failure, such as the C
//! library's `exit`, in a loop clause that Kani evaluates in the function, which would end the path
//! before the loop.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

unsafe extern "C" {
    fn exit(code: i32) -> !;
}

macro_rules! or_exit {
    ($t:expr) => {{
        if true {
            unsafe { exit(0) };
        }
        $t
    }};
}

fn modifies_foreign_exit() {
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 3)]
    #[kani::loop_modifies(or_exit!(&i))]
    while i < 3 {
        i += 1;
    }
    assert!(i == 3);
}

#[kani::proof]
fn check() {
    modifies_foreign_exit();
}
