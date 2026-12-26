// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options --cbmc-args --object-bits 12

//! A `frees` item out of the gate, at a release that is undefined behavior: the stub frees a `Box`
//! while a strongly protected `&u8` argument of the enclosing function points into it. The pointer
//! to the pointee is a local raw pointer, so nothing is stored in memory before the call, and the
//! stub's replay of the `frees` item is the release's only event of the borrow state (its drop runs
//! in specification mode). Kani reports the protector's violation there. Miri: the deallocation is
//! undefined behavior (it would disable the protected tag).

#[cfg_attr(kani, kani::footprint(frees(b)))]
fn consume(b: Box<u8>) {
    drop(b)
}

#[cfg(kani)]
#[kani::proof_for_contract(consume)]
#[kani::pointer_harness(1)]
fn check_consume() {
    consume(Box::new(kani::any()));
}

fn outer(x: &u8, b: Box<u8>) {
    let _ = x;
    consume(b);
}

fn caller_body() {
    let b = Box::new(0u8);
    let p: *const u8 = &raw const *b;
    outer(unsafe { &*p }, b);
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(consume)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
