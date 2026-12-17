// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! With `-Z aliasing-checks`, a call of `enter_contract_clause_guard` that Kani's contract macros
//! did not write fails as undecided: it would turn the checks off until its guard is dropped. Kani
//! recognizes its macro crate by where the compiler loaded it from, not by its name, which any
//! dependency can take: the bracket that a dependency named `kani_macros` writes is not the
//! contract macros'. Accepted, it would hide the write through `px`, after which the read of `s`
//! is undefined behavior in Tree Borrows.

#[kani::proof]
fn plain() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    kani_macros::quiet!(unsafe { *px = 1 });
    let _w = *s;
}
