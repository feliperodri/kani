// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A generic target whose instance `f::<A>` is recursive (through `A::next`) and `f::<B>` is not.
//! The footprint `rd(p)` is false (the body writes `*p`): neither proof verifies. Which checks fail
//! depends on the order in which Kani's contract instrumentation sees the two instances: the two
//! share their replacement's closure, which the instance that is not recursive marks unused, so a
//! re-entry of `f::<A>` may reach its emptied body (`unreachable code`).

trait Tr {
    unsafe fn next(p: *mut u8, n: u8) -> u8;
}
struct A;
struct B;
impl Tr for A {
    unsafe fn next(p: *mut u8, n: u8) -> u8 {
        unsafe { f::<A>(p, n) }
    }
}
impl Tr for B {
    unsafe fn next(_p: *mut u8, _n: u8) -> u8 {
        0
    }
}

#[kani::footprint(rd(p))]
#[kani::requires(n <= 1)]
#[kani::modifies(p)]
unsafe fn f<T: Tr>(p: *mut u8, n: u8) -> u8 {
    if n > 0 {
        unsafe {
            *p = 4;
            T::next(p, n - 1)
        }
    } else {
        unsafe { *p }
    }
}

mod proofs {
    use super::*;
    #[kani::proof_for_contract(f)]
    fn check_a() {
        let mut x: u8 = kani::any();
        let n: u8 = kani::any();
        let _ = unsafe { f::<A>(&raw mut x, n) };
    }
    #[kani::proof_for_contract(f)]
    fn check_both() {
        let mut x: u8 = kani::any();
        let mut y: u8 = kani::any();
        let _ = unsafe { f::<B>(&raw mut x, 0) };
        let _ = unsafe { f::<A>(&raw mut y, kani::any()) };
    }
}
