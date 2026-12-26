// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z aliasing-footprints -Z function-contracts -Z stubbing -Z aliasing-footprints-ungated -Z unstable-options

//! `walk` recurses through a function pointer in a field of `*node`, a raw pointer argument that
//! the footprint reads. The window (16 bytes) holds a `Node`, so the generated harness puts `node`
//! in its buffer, whose arbitrary bytes make the call through the pointer: the proof fails. The
//! caller's `Node` holds `walk` itself; only the inner frame (`n == 0` with a hook) writes through
//! `p`. The stub stays GATED in the ungated mode, since Kani also counts such a call as one that
//! may recurse. Miri: the write disables `s`, and reading `s` is undefined behavior.

struct Node {
    next: Option<unsafe fn(*mut u8, u8, *const Node)>,
}

#[cfg_attr(kani, kani::footprint(rd(p), rd(node)))]
unsafe fn walk(p: *mut u8, n: u8, node: *const Node) {
    match unsafe { (*node).next } {
        Some(next) if n > 0 => unsafe { next(p, n - 1, node) },
        Some(_) => unsafe { *p = 1 },
        None => {}
    }
    let _v = unsafe { *p };
}

#[cfg(kani)]
#[kani::proof_for_contract(walk)]
#[kani::pointer_harness(16)]
fn check_walk() {
    let mut a: u8 = kani::any();
    let nd = Node { next: None };
    unsafe { walk(&raw mut a, kani::any(), &raw const nd) };
}

fn caller_body() {
    let mut x = 0u8;
    let px = &raw mut x;
    let s: &u8 = unsafe { &*px };
    let nd = Node { next: Some(walk) };
    unsafe { walk(px, 1, &raw const nd) };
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
