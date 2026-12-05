// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks

// A closure body has one local per argument, but its callers pass the arguments after the
// environment as one tuple, whose walk reaches one level less deep into each argument than the
// walk of the argument as a root.
// ub_closure_arg_tuple_depth through `Box<dyn FnOnce>`: the vtable shim of
// `FnOnce::call_once` passes the tuple on to the closure body.
// A control: it verified on a8658c727 (once 9facc6f78 aligned the shim), but on TB0 the shim
// itself shifted the slots and the write failed closed, as it does now.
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
fn control_closure_arg_tuple_depth_dyn_fnonce() {
    let mut x = 0i32;
    let r = &mut x;
    let p_bad: *mut i32 = r as *mut i32;
    let q: *mut i32 = &raw mut x;
    unsafe { *q = 1 };
    let f: Box<dyn FnOnce(D8, *mut i32)> =
        Box::new(|a: D8, _q: *mut i32| unsafe { *a.0.0.0.0.0.0.0.0 = 2 });
    f(wrap(p_bad), q);
}
