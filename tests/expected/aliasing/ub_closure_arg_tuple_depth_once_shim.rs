// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A closure body has one local per argument, but its callers pass the arguments after the
// environment as one tuple, whose walk reaches one level less deep into each argument than the
// walk of the argument as a root.
// ub_closure_arg_tuple_depth through `FnOnce::call_once` of an `Fn` closure: the
// `ClosureOnceShim` passes the tuple on to the closure body.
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

#[inline(never)]
fn call_once<F: FnOnce(D8, *mut i32)>(f: F, a: D8, q: *mut i32) {
    f(a, q)
}

#[kani::proof]
fn ub_closure_arg_tuple_depth_once_shim() {
    let mut x = 0i32;
    let r = &mut x;
    let p_bad: *mut i32 = r as *mut i32;
    let q: *mut i32 = &raw mut x;
    unsafe { *q = 1 };
    call_once(|a: D8, _q: *mut i32| unsafe { *a.0.0.0.0.0.0.0.0 = 2 }, wrap(p_bad), q);
}
