// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A `return` that a macro expands to, in a `modifies` target of a function with a footprint. The
//! contract macros cannot see it, and they evaluate `modifies` targets without a closure of their
//! own. The stub evaluates its targets after its gate: where `c` holds, the `return` would leave
//! the stub before its result havoc, its postconditions and its keeps. The proof evaluates them
//! before the body, which would not run where `c` holds. The compiler's check of the clauses'
//! regions reports the clause after macro expansion. Behind it, the stub's and the proof's own
//! checks at their returns (that the stub's checks ended, that the proof's end check ran) would
//! still fail both closed.

macro_rules! target_or_leave {
    ($p:expr, $c:expr) => {{
        if $c {
            return None;
        }
        $p
    }};
}

#[kani::footprint(wr(p))]
#[kani::modifies(target_or_leave!(p, c))]
unsafe fn f(p: *mut u8, c: bool) -> Option<u8> {
    unsafe { *p = 9 };
    Some(1)
}

#[kani::proof_for_contract(f)]
#[kani::pointer_harness(1)]
fn check_f() {
    let mut a: u8 = kani::any();
    let _ = unsafe { f(&raw mut a, kani::any()) };
}

#[kani::proof]
#[kani::stub_verified(f)]
fn caller() {
    let mut x = 0u8;
    let _ = unsafe { f(&raw mut x, true) };
}
