// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options

//! `walk` never calls through the function pointer in `(*node).next`: it writes through `p` when
//! the field is `Some`. The window (1 byte) is smaller than `Node`, so the generated harness keeps
//! the harness's own `Node`, whose field can only be `None`, and the proof's runs never write. The
//! gate checks the pointee's value, takes one that holds a function pointer as one it cannot check,
//! and the stub stays GATED in the ungated mode. Miri: the write disables `s`, and reading `s` is
//! undefined behavior. The stub only reads.

struct Node {
    next: Option<fn()>,
}

fn noop() {}

#[cfg_attr(kani, kani::footprint(rd(p), rd(node)))]
unsafe fn walk(p: *mut u8, node: *const Node) {
    if unsafe { (*node).next }.is_some() {
        unsafe { *p = 1 };
    }
    let _v = unsafe { *p };
}

#[cfg(kani)]
#[kani::proof_for_contract(walk)]
#[kani::pointer_harness(1)]
fn check_walk() {
    let mut a: u8 = kani::any();
    let nd = Node { next: None };
    unsafe { walk(&raw mut a, &raw const nd) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let nd = Node { next: Some(noop) };
    unsafe { walk(px, &raw const nd) };
    let _v = *s;
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub_verified(walk)]
fn caller() {
    caller_body()
}

fn main() {
    caller_body()
}
