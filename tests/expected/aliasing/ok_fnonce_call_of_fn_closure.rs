// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! Control for `ub_fnmut_call_of_fn_closure`: `Fn` and `FnMut` closures called through
//! `FnOnce::call_once`, whose adapter shim takes the closure by value and calls its body with a
//! reference of the body's own type. The closures write their cells, and the checks verify the
//! program as Miri accepts it.

use std::cell::Cell;

#[inline(never)]
fn go<F: FnOnce() -> u8>(f: F) -> u8 {
    f()
}

#[cfg_attr(kani, kani::proof)]
fn ok_fnonce_call_of_fn_closure() {
    let cell = Cell::new(0u8);
    let by_ref = || {
        cell.set(cell.get() + 1);
        cell.get()
    };
    assert!(go(by_ref) == 1);
    let mut n = 0u8;
    let by_mut = || {
        n += 2;
        n
    };
    assert!(go(by_mut) == 2);
    let owned = Cell::new(5u8);
    assert!(
        go(move || {
            owned.set(6);
            owned.get()
        }) == 6
    );
}

fn main() {
    ok_fnonce_call_of_fn_closure()
}
