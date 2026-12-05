// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A closure body has one local per argument, but its callers pass the arguments after the
// environment as one tuple, whose walk reaches one level less deep into each argument than the
// walk of the argument as a root.
// A reference after a pointer the tuple's walk leaves out gets its own tag and its protector:
// writing to its pointee through its raw parent while the closure runs is UB.
struct D1(*mut i32);
struct D2(D1);
struct D3(D2);
struct D4(D3);
struct D5(D4);
struct D6(D5);
struct D7(D6);
struct D8(D7);

fn wrap(p: *mut i32) -> D8 {
    D8(D7(D6(D5(D4(D3(D2(D1(p))))))))
}

#[kani::proof]
fn ub_closure_ref_after_deep_protector() {
    let mut x = 0i32;
    let mut y = 0i32;
    let p: *mut i32 = &raw mut y;
    let q: *mut i32 = &raw mut x;
    let f = |_a: D8, r: &mut i32, alias: *mut i32| {
        *r = 1;
        unsafe { *alias = 2 }; // a foreign write while `r` is protected
    };
    f(wrap(p), unsafe { &mut *q }, q);
}
