// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z loop-contracts

//! Control flow that a macro expands to in a loop clause that Kani evaluates in the function,
//! before or in the loop, is rejected: it would leave the function, the loop or an enclosing loop
//! before the loop runs. The checks of the macros cannot see it. The loop contract macros type-check
//! each clause as the body of a closure, so the compiler rejects a `break`, a `continue` or a `?`
//! there; the forms that a closure accepts are in `loop-contract-macro-exits-calls`.

#![feature(stmt_expr_attributes, proc_macro_hygiene)]

macro_rules! or_break {
    ($t:expr) => {{
        if true {
            break;
        }
        $t
    }};
}

macro_rules! or_continue {
    ($t:expr) => {{
        if true {
            continue;
        }
        $t
    }};
}

macro_rules! or_leave {
    ($l:lifetime, $t:expr) => {{
        if true {
            break $l;
        }
        $t
    }};
}

macro_rules! get {
    ($e:expr) => {
        $e?
    };
}

fn modifies_break() {
    loop {
        let mut i: u8 = 0;
        #[kani::loop_invariant(i <= 3)]
        #[kani::loop_modifies(or_break!(&i))]
        while i < 3 {
            i += 1;
        }
        assert!(i == 3);
        break;
    }
}

fn modifies_continue() {
    let mut rounds: u8 = 0;
    while rounds < 2 {
        rounds += 1;
        let mut i: u8 = 0;
        #[kani::loop_invariant(i <= 3)]
        #[kani::loop_modifies(&rounds, or_continue!(&i))]
        while i < 3 {
            i += 1;
        }
        assert!(i == 3);
    }
}

fn modifies_labeled_break() {
    'blk: {
        let mut i: u8 = 0;
        #[kani::loop_invariant(i <= 3)]
        #[kani::loop_modifies(or_leave!('blk, &i))]
        while i < 3 {
            i += 1;
        }
        assert!(i == 3);
    }
}

fn on_entry_try(c: Option<u8>) -> Option<u8> {
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 3 && on_entry(get!(c)) < 10)]
    while i < 3 {
        i += 1;
    }
    Some(i)
}

fn for_on_entry_try(c: Option<u8>) -> Option<u8> {
    let mut sum: u8 = 0;
    #[kani::loop_invariant(sum <= 3 && on_entry(get!(c)) < 10)]
    for _ in [1u8, 1, 1] {
        sum += 1;
    }
    Some(sum)
}

fn prev_try(c: Option<u8>) -> Option<u8> {
    let mut i: u8 = 0;
    #[kani::loop_invariant(i <= 3 && prev(get!(c)) < 10)]
    while i < 3 {
        i += 1;
    }
    Some(i)
}

#[kani::proof]
fn check() {
    modifies_break();
    modifies_continue();
    modifies_labeled_break();
    let _ = on_entry_try(kani::any());
    let _ = for_on_entry_try(kani::any());
    let _ = prev_try(kani::any());
}
