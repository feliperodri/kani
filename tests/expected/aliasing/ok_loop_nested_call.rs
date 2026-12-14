// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks -Z loop-contracts
//! Two nested loops with contracts; the inner one adds to a counter of the function through a
//! call with a mutable and a shared reference argument. Miri finds no undefined behavior. The inner
//! loop's blocks are its natural loop: the outer loop's blocks, which reach the inner head again
//! through the outer back edge, enter the inner loop and record its snapshot there, and the outer
//! loop's ghost locals are not in the inner loop's write set.

#![feature(stmt_expr_attributes)]
#![feature(proc_macro_hygiene)]

fn add_to(dst: &mut u32, src: &u32) {
    *dst = dst.wrapping_add(*src);
}

fn nested_bump(n: u32, m: u32) -> u32 {
    let mut x: u32 = 0;
    let y: u32 = 1;
    let mut i: u32 = 0;
    #[kani::loop_invariant(i <= n)]
    #[kani::loop_modifies(&i, &x)]
    while i < n {
        let mut j: u32 = 0;
        #[kani::loop_invariant(j <= m)]
        #[kani::loop_modifies(&j, &x)]
        while j < m {
            add_to(&mut x, &y);
            j += 1;
        }
        i += 1;
    }
    x
}

#[kani::proof]
fn ok_loop_nested_call() {
    core::hint::black_box(nested_bump(2, 3));
}
