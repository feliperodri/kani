// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! `Option::unwrap` on `None` calls `core::option::unwrap_failed`, which can only panic: the
//! checks may run it without instrumentation, and the panic must still be reported.

#[kani::proof]
fn ok_panic_path_unwrap_none() {
    let mut x = 1u8;
    let r = &mut x;
    *r = 2;
    let o: Option<&mut u8> = if kani::any() { Some(r) } else { None };
    let v = o.unwrap();
    *v = 3;
}
