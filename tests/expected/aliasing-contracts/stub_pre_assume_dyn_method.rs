// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12

//! A precondition that assumes `false`, in the stub of a trait method called through `&dyn Tr`:
//! the vtable holds the method itself, so the call has no covers at its site. `S` has the
//! precondition above the footprint, `SFpFirst` below it; the attributes expand top-down, and both
//! stubs start before their preconditions, where their gates fail. Both bodies write through a
//! pointer derived from a shared reference (undefined behavior in Miri). The proofs fail closed:
//! the precondition cuts every execution of the check, which then checks no footprint.

trait Tr {
    unsafe fn m(&self, p: *mut u8);
}

struct S;
struct SFpFirst;

impl Tr for S {
    #[kani::requires({ kani::assume(false); true })]
    #[kani::footprint(rd(p))]
    unsafe fn m(&self, p: *mut u8) {
        unsafe { *p = 1 };
    }
}

impl Tr for SFpFirst {
    #[kani::footprint(rd(p))]
    #[kani::requires({ kani::assume(false); true })]
    unsafe fn m(&self, p: *mut u8) {
        unsafe { *p = 1 };
    }
}

#[kani::proof_for_contract(<S as Tr>::m)]
fn check_s() {
    let mut a: u8 = kani::any();
    unsafe { S.m(&raw mut a) };
}

#[kani::proof_for_contract(<SFpFirst as Tr>::m)]
fn check_s_fp_first() {
    let mut a: u8 = kani::any();
    unsafe { SFpFirst.m(&raw mut a) };
}

fn dyn_body(t: &dyn Tr) {
    let x: u8 = 0;
    let p = &x as *const u8 as *mut u8;
    unsafe { t.m(p) };
}

#[kani::proof]
#[kani::stub_verified(<S as Tr>::m)]
fn dyn_canonical() {
    dyn_body(std::hint::black_box(&S))
}

#[kani::proof]
#[kani::stub_verified(<SFpFirst as Tr>::m)]
fn dyn_swapped() {
    dyn_body(std::hint::black_box(&SFpFirst))
}
