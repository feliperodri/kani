// Extracted from verify-rust-std Challenge 9 (vstd/library/core/src/time.rs, `mod duration_verify`)
// to run on the toolchain's own `core::time::Duration`, because Soteria cannot compile harnesses
// inside `core`. Changes: `proof_for_contract(f)` -> `proof`, and each `#[ensures]` of `f` is checked
// with an `assert!` after the call, written with public accessors (`is_safe()` is
// `subsec_nanos() < NANOS_PER_SEC`). `kani::any::<Duration>()` becomes `any_duration()` (the
// Arbitrary impl in core is the same `Duration::new(any, any)`).
#![allow(unused)]
use std::time::Duration;
const NANOS_PER_SEC: u32 = 1_000_000_000;
fn is_safe(d: &Duration) -> bool { d.subsec_nanos() < NANOS_PER_SEC }
fn any_duration() -> Duration { let secs = kani::any::<u64>(); let nanos = kani::any::<u32>(); Duration::new(secs, nanos) }
fn safe_duration() -> Duration {
    let secs = kani::any::<u64>();
    let nanos = kani::any::<u32>();
    kani::assume(nanos < NANOS_PER_SEC || secs.checked_add((nanos / NANOS_PER_SEC) as u64).is_some());
    Duration::new(secs, nanos)
}

#[kani::proof]
fn duration_new() { let d = safe_duration(); assert!(is_safe(&d)); }
#[kani::proof]
#[kani::should_panic]
fn duration_new_panics() { let secs = kani::any::<u64>(); let nanos = kani::any::<u32>(); let d = Duration::new(secs, nanos); assert!(is_safe(&d)); }

#[kani::proof]
fn duration_as_secs() { let dur = safe_duration(); let _ = dur.as_secs(); }
#[kani::proof]
#[kani::should_panic]
fn duration_as_secs_panics() { let dur = any_duration(); let _ = dur.as_secs(); }

#[kani::proof]
fn duration_subsec_millis() { let dur = safe_duration(); let r = dur.subsec_millis(); assert!(r == dur.subsec_nanos() / 1_000_000); }
#[kani::proof]
#[kani::should_panic]
fn duration_subsec_millis_panics() { let dur = any_duration(); let _ = dur.subsec_millis(); }

#[kani::proof]
fn duration_subsec_micros() { let dur = safe_duration(); let r = dur.subsec_micros(); assert!(r == dur.subsec_nanos() / 1_000); }
#[kani::proof]
#[kani::should_panic]
fn duration_subsec_micros_panics() { let dur = any_duration(); let _ = dur.subsec_micros(); }

#[kani::proof]
fn duration_subsec_nanos() { let dur = safe_duration(); let _ = dur.subsec_nanos(); }
#[kani::proof]
#[kani::should_panic]
fn duration_subsec_nanos_panics() { let dur = any_duration(); let _ = dur.subsec_nanos(); }

#[kani::proof]
fn duration_as_millis() { let dur = safe_duration(); let r = dur.as_millis(); assert!(r == dur.as_secs() as u128 * 1000 + (dur.subsec_nanos() / 1_000_000) as u128); }
#[kani::proof]
#[kani::should_panic]
fn duration_as_millis_panics() { let dur = any_duration(); let _ = dur.as_millis(); }

#[kani::proof]
fn duration_as_micros() { let dur = safe_duration(); let r = dur.as_micros(); assert!(r == dur.as_secs() as u128 * 1_000_000 + (dur.subsec_nanos() / 1_000) as u128); }
#[kani::proof]
#[kani::should_panic]
fn duration_as_micros_panics() { let dur = any_duration(); let _ = dur.as_micros(); }

#[kani::proof]
fn duration_as_nanos() { let dur = safe_duration(); let _ = dur.as_nanos(); }
#[kani::proof]
#[kani::should_panic]
fn duration_as_nanos_panics() { let dur = any_duration(); let _ = dur.as_nanos(); }

#[kani::proof]
fn duration_checked_add() { let d0 = safe_duration(); let d1 = safe_duration(); let r = d0.checked_add(d1); assert!(r.is_none() || is_safe(&r.unwrap())); }
#[kani::proof]
#[kani::should_panic]
fn duration_checked_add_panics() { let d0 = any_duration(); let d1 = any_duration(); let _ = d0.checked_add(d1); }

#[kani::proof]
fn duration_checked_sub() { let d0 = safe_duration(); let d1 = safe_duration(); let r = d0.checked_sub(d1); assert!(r.is_none() || is_safe(&r.unwrap())); }
#[kani::proof]
#[kani::should_panic]
fn duration_checked_sub_panics() { let d0 = any_duration(); let d1 = any_duration(); let _ = d0.checked_sub(d1); }

#[kani::proof]
fn duration_checked_mul() { let d0 = safe_duration(); let amt = kani::any::<u32>(); let r = d0.checked_mul(amt); assert!(r.is_none() || is_safe(&r.unwrap())); }
#[kani::proof]
#[kani::should_panic]
fn duration_checked_mul_panics() { let d0 = any_duration(); let amt = kani::any::<u32>(); let _ = d0.checked_mul(amt); }

#[kani::proof]
fn duration_checked_div() { let d0 = safe_duration(); let amt = kani::any::<u32>(); let r = d0.checked_div(amt); assert!(amt == 0 || is_safe(&r.unwrap())); }
#[kani::proof]
#[kani::should_panic]
fn duration_checked_div_panics() { let d0 = any_duration(); let amt = kani::any::<u32>(); let _ = d0.checked_div(amt); }
