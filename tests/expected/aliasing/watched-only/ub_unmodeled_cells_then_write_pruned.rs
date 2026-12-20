// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A shared reborrow whose `UnsafeCell` bytes the checks do not know (a value that ends in a trait
//! object) fails as "cannot check" without stopping the execution (`Action::UnmodeledRetag`); then
//! a write through the disabled parent. Miri: UB at the reborrow, which reads through the disabled
//! parent. The monitor's state after the reborrow misses its read, so a report of the write would
//! follow a result that was not `OK`, which the proof's no-false-alarm theorem does not cover: the
//! run gives none (`WATCHED_OPT_PRUNE`), and the harness fails at the reborrow, as inconclusive.
use std::cell::Cell;

trait Tr {
    fn get(&self) -> u8;
}
struct S {
    c: Cell<u8>,
}
impl Tr for S {
    fn get(&self) -> u8 {
        self.c.get()
    }
}
#[repr(C)]
struct W<T: ?Sized> {
    a: [u8; 4],
    t: T,
}

#[kani::proof]
fn ub_unmodeled_cells_then_write_pruned() {
    let mut x = W { a: [0; 4], t: S { c: Cell::new(0) } };
    let p = &mut x as *mut W<S>;
    let r1: &mut W<dyn Tr> = unsafe { &mut *p };
    unsafe { (*p).a[0] = 1 };
    let r2: &W<dyn Tr> = &*r1;
    let _q = r2 as *const W<dyn Tr>;
    r1.a[0] = 2;
}
