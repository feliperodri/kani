// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A `fn(*mut u8)` called through a function pointer transmuted to `fn(Nest10)`, where `Nest10`
//! is ten nested single-field structs around a `&mut u8`: the value is built in memory and passed
//! in place (custom MIR, so that no copy retags it first). Miri retags the argument at the
//! caller's type, so the inner reference is protected while the callee runs, and the callee's
//! write through another pointer is undefined behavior. The reference is nested too deeply for
//! the checks to track its tag, so the retag at the caller's type fails as unsupported.
#![feature(custom_mir, core_intrinsics)]
#![allow(internal_features)]
use std::intrinsics::mir::*;
use std::mem::MaybeUninit;

static mut ALIAS: *mut u8 = std::ptr::null_mut();
#[allow(dead_code)]
pub struct Nest1<'a>(&'a mut u8);
#[allow(dead_code)]
pub struct Nest2<'a>(Nest1<'a>);
#[allow(dead_code)]
pub struct Nest3<'a>(Nest2<'a>);
#[allow(dead_code)]
pub struct Nest4<'a>(Nest3<'a>);
#[allow(dead_code)]
pub struct Nest5<'a>(Nest4<'a>);
#[allow(dead_code)]
pub struct Nest6<'a>(Nest5<'a>);
#[allow(dead_code)]
pub struct Nest7<'a>(Nest6<'a>);
#[allow(dead_code)]
pub struct Nest8<'a>(Nest7<'a>);
#[allow(dead_code)]
pub struct Nest9<'a>(Nest8<'a>);
#[allow(dead_code)]
pub struct Nest10<'a>(Nest9<'a>);

#[inline(never)]
pub fn callee(_p: *mut u8) {
    unsafe { *ALIAS = 2 };
}

#[custom_mir(dialect = "runtime", phase = "optimized")]
fn call_deep(f: fn(Nest10<'static>), b: *mut Nest10<'static>) {
    mir! {
        let _unit: ();
        {
            Call(_unit = f(Move(*b)), ReturnTo(done), UnwindUnreachable())
        }
        done = {
            Return()
        }
    }
}

#[kani::proof]
fn ub_fn_ptr_deep_newtype_in_place() {
    let f: fn(Nest10<'static>) = unsafe { std::mem::transmute(callee as fn(*mut u8)) };
    let x: *mut u8 = Box::into_raw(Box::new(0u8));
    unsafe { ALIAS = x };
    let slot: *mut MaybeUninit<Nest10<'static>> = Box::into_raw(Box::new(MaybeUninit::uninit()));
    let d: *mut Nest10<'static> = slot as *mut Nest10<'static>;
    unsafe { (d as *mut &'static mut u8).write(&mut *x) };
    call_deep(f, d);
}
