// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
// kani-flags: -Z aliasing-checks
//! A reference passed to `Formatter::debug_c_like_enum_write_str`, which Kani replaces with a model of its own after the
//! aliasing checks, keeps its own read: the model's body has no entry retag to read it. `r` was
//! disabled by a write of the whole formatter through its parent, so the reborrow the call makes
//! of it is undefined behavior.

#![feature(fmt_helpers_for_derive)]
#![feature(formatting_options)]

use std::fmt::{Formatter, FormattingOptions, Write};

struct Sink;

impl Write for Sink {
    fn write_str(&mut self, _s: &str) -> std::fmt::Result {
        Ok(())
    }
}

#[inline(never)]
fn format(f: &mut Formatter<'_>) {
    let p: *mut Formatter<'_> = f;
    let r: &mut Formatter<'_> = unsafe { &mut *p };
    unsafe { p.write(p.read()) };
    let _ = Formatter::debug_c_like_enum_write_str(r, "A B", 0);
}

#[kani::proof]
fn ub_call_arg_reborrow_fmt_enum_helper_model() {
    let mut s = Sink;
    let mut f = Formatter::new(&mut s, FormattingOptions::new());
    format(&mut f);
}
