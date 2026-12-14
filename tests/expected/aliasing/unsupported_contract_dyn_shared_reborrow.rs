// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z function-contracts

//! A function with a contract calls a method through a raw `dyn` pointer, which reborrows the
//! pointee as a shared reference. The checks cannot check that reborrow, since they do not know
//! which bytes of a `dyn` pointee are inside an `UnsafeCell`, so the proof fails as unsupported.
//! Getting there needs the pointee's size, which Kani's size models compute from the vtable: the
//! contract instrumentation must leave them alone when the aliasing model calls them, or symbolic
//! execution stalls in its write-set code.

trait Get {
    fn get(&self) -> u32;
}

struct S {
    v: u32,
}

impl Get for S {
    fn get(&self) -> u32 {
        self.v
    }
}

#[kani::requires(true)]
unsafe fn read_dyn(p: *const dyn Get) -> u32 {
    unsafe { (*p).get() }
}

#[kani::proof_for_contract(read_dyn)]
fn check_read_dyn() {
    let s = S { v: kani::any() };
    let p: *const dyn Get = &s;
    unsafe { read_dyn(p) };
}
