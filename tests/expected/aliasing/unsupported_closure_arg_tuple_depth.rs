// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A closure body has one local per argument, but its callers pass the arguments after the
// environment as one tuple, whose walk reaches one level less deep into each argument than the
// walk of the argument as a root.
// Clean twin of ub_closure_arg_tuple_depth (`p_ok` is valid, Miri accepts it). The caller's
// tuple does not track the pointer 9 levels below it, so its tag is unknown on both sides and the
// write fails closed.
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
fn unsupported_closure_arg_tuple_depth() {
    let mut x = 0i32;
    let q: *mut i32 = &raw mut x;
    unsafe { *q = 1 };
    let p_ok: *mut i32 = &raw mut x;
    let f = |a: D8, _q: *mut i32| unsafe { *a.0.0.0.0.0.0.0.0 = 2 };
    f(wrap(p_ok), q);
}
