// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

//! A reachable closure that lies in an anonymous constant of another crate. `thread_local!` in
//! `std` builds the accessor closure of a thread-local in an inline `const` block, and
//! `std::thread::panicking` reaches the one of `LOCAL_PANIC_COUNT`. The checks look for a function
//! contract around every reachable closure; crate metadata stores no attributes for anonymous
//! constants, so they must not ask for them (the compiler used to panic here). The closure is not
//! a contract's replacement, and the harness verifies.

#[kani::proof]
fn ok_contract_closure_in_extern_const() {
    assert!(!std::thread::panicking());
}
