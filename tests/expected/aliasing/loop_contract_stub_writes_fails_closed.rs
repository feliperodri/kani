// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts -Z stubbing -Z unstable-options --cbmc-args --object-bits 12
//! A loop with a contract calls `touch`, which the harness replaces by a stub (`#[kani::stub]`)
//! that writes through its argument, while `touch` itself only reads. The loop's roots come from
//! `touch`'s own body, so they count no write, and every watched slot is one that the loop may
//! write through. The stub's write through a fresh `&mut *r` disables `j`, a shared reborrow of `r`
//! made before the loop: only the check where each iteration ends that the slots the loop writes
//! through stay valid sees it, and the loop fails as unsupported. Without that check, the head
//! would keep `j` valid and the read through `j` after the loop would pass. Miri runs the stubbed
//! program (without Kani, `touch` is the stub's body): the read through `j` is undefined behavior.
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

/// The function the harness stubs: it only reads through its argument.
#[cfg(kani)]
#[inline(never)]
fn touch(q: &mut u8) -> u8 {
    *q
}
/// Without Kani, the program is the stubbed one.
#[cfg(not(kani))]
#[inline(never)]
fn touch(q: &mut u8) -> u8 {
    touch_stub(q)
}

/// The stub: it writes through its argument.
#[inline(never)]
fn touch_stub(q: &mut u8) -> u8 {
    *q = 1;
    0
}

fn harness_body() {
    let mut x = 0u8;
    let r: &mut u8 = &mut x;
    *r = 5;
    let xp: *mut u8 = r as *mut u8;
    let j: *const u8 = &*r;
    let mut i: u8 = 0;
    #[cfg_attr(kani, kani::loop_invariant(i <= 1))]
    #[cfg_attr(kani, kani::loop_modifies(&i, xp))]
    while i < 1 {
        let _ = touch(&mut *r);
        i += 1;
    }
    let _ = xp;
    let _v = unsafe { *j };
}

#[cfg(kani)]
#[kani::proof]
#[kani::stub(touch, touch_stub)]
fn stubbed_loop() {
    harness_body()
}

fn main() {
    harness_body()
}
