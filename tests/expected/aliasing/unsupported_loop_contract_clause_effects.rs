// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z unstable-options --cbmc-args --object-bits 12
//! Loop contracts whose clauses change or cut the state when they are evaluated: a write in Rust,
//! a call of the C function `memmove`, an assumption, an allocation, a write in a function the
//! invariant calls, and writes in the code of `on_entry`, `prev`, `loop_modifies` and
//! `loop_decreases`. The program never evaluates them, so `x` keeps the value 1 (each function
//! asserts it, and Miri runs them all without a failure); each function fails closed where it
//! starts.
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

use std::ffi::c_void;

extern "C" {
    fn memmove(d: *mut c_void, s: *const c_void, n: usize) -> *mut c_void;
}

fn zero_it(q: *mut u8) -> bool {
    unsafe { *q = 0 };
    true
}

fn rust_write(n: u8) {
    let mut x = 1u8;
    let q = &raw mut x;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= n && { unsafe { *q = 0 }; true }))]
    #[cfg_attr(kani, kani::loop_modifies(&i, q))]
    while i < n {
        i += 1;
    }
    assert!(x == 1);
}

fn c_memmove(n: u8) {
    let mut x = 1u8;
    let zero = 0u8;
    let q = &raw mut x;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= n && {
        unsafe { memmove(q as *mut c_void, &raw const zero as *const c_void, 1) };
        true
    }))]
    #[cfg_attr(kani, kani::loop_modifies(&i, q))]
    while i < n {
        i += 1;
    }
    assert!(x == 1);
}

fn assumes(n: u8) {
    let x = 1u8;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= n && { kani::assume(x == 0); true }))]
    #[cfg_attr(kani, kani::loop_modifies(&i))]
    while i < n {
        i += 1;
    }
    assert!(x == 1);
}

fn allocates(n: u8) {
    let x = 1u8;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= n && *Box::new(true)))]
    #[cfg_attr(kani, kani::loop_modifies(&i))]
    while i < n {
        i += 1;
    }
    assert!(x == 1);
}

fn calls_a_writer(n: u8) {
    let mut x = 1u8;
    let q = &raw mut x;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= n && zero_it(q)))]
    #[cfg_attr(kani, kani::loop_modifies(&i, q))]
    while i < n {
        i += 1;
    }
    assert!(x == 1);
}

fn on_entry_write(n: u8) {
    let mut x = 1u8;
    let q = &raw mut x;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= n && on_entry({ unsafe { *q = 0 }; 0u8 }) == 0))]
    #[cfg_attr(kani, kani::loop_modifies(&i, q))]
    while i < n {
        i += 1;
    }
    assert!(x == 1);
}

fn prev_write(n: u8) {
    let mut x = 1u8;
    let q = &raw mut x;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= n && prev({ unsafe { *q = 0 }; i }) < n))]
    #[cfg_attr(kani, kani::loop_modifies(&i, q))]
    while i < n {
        i += 1;
    }
    assert!(x == 1);
}

fn modifies_write(n: u8) {
    let mut x = 1u8;
    let q = &raw mut x;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= n))]
    #[cfg_attr(kani, kani::loop_modifies(&i, { unsafe { *q = 0 }; q }))]
    while i < n {
        i += 1;
    }
    assert!(x == 1);
}

fn decreases_write(n: u8) {
    let mut x = 1u8;
    let q = &raw mut x;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= n))]
    #[cfg_attr(kani, kani::loop_modifies(&i, q))]
    #[cfg_attr(kani, kani::loop_decreases({ unsafe { *q = 0 }; n - i }))]
    while i < n {
        i += 1;
    }
    assert!(x == 1);
}

#[cfg(kani)]
mod harnesses {
    use super::*;

    #[kani::proof]
    fn check_rust_write() {
        rust_write(kani::any())
    }

    #[kani::proof]
    fn check_c_memmove() {
        c_memmove(kani::any())
    }

    #[kani::proof]
    fn check_assumes() {
        assumes(kani::any())
    }

    #[kani::proof]
    fn check_allocates() {
        allocates(kani::any())
    }

    #[kani::proof]
    fn check_calls_a_writer() {
        calls_a_writer(kani::any())
    }

    #[kani::proof]
    fn check_on_entry_write() {
        on_entry_write(kani::any())
    }

    #[kani::proof]
    fn check_prev_write() {
        prev_write(kani::any())
    }

    #[kani::proof]
    fn check_modifies_write() {
        modifies_write(kani::any())
    }

    #[kani::proof]
    fn check_decreases_write() {
        decreases_write(kani::any())
    }
}

fn main() {
    rust_write(2);
    c_memmove(2);
    assumes(2);
    allocates(2);
    calls_a_writer(2);
    on_entry_write(2);
    prev_write(2);
    modifies_write(2);
    decreases_write(2);
}
