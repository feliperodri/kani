// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z quantifiers -Z unstable-options

//! A predicate of `kani::alias` in the predicate of a quantifier, without the aliasing checks: an
//! error too. Without the checks, the `kani::alias` predicate fails as unsupported where it runs,
//! which the value of a quantifier's predicate cannot carry either.

#[kani::proof]
fn alias_in_forall_no_checks() {
    let mut x = 0u8;
    let p = &raw mut x;
    let r = unsafe { &mut *p };
    *r = 1;
    unsafe { *p = 2 };
    assert!(kani::forall!(|_j in (0, 1)| kani::alias::usable_wr(&r)));
}
