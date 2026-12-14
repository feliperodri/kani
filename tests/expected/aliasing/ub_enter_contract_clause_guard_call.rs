// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// The guard of a contract clause's specification mode is for the contract macros only: a harness
// that takes one around a write fails as unsupported, at the call. (In the program, the write
// through `px` disables `s`, and the read of `s` is undefined behavior in Tree Borrows.)

#[kani::proof]
fn guarded() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s = unsafe { &*px };
    {
        let _guard = kani::internal::enter_contract_clause_guard();
        unsafe { *px = 1 };
    }
    let _w = *s;
}
