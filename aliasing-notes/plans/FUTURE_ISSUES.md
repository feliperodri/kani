# Aliasing checks: issues to file when the Kani PR goes out

Each entry becomes one GitHub issue, linked from the PR. Keep reproducers next to them.

## Merge blocker (note in the PR, not an issue)

- The PR needs a CBMC release that contains diffblue/cbmc#9238 (pointer-constant cast folding
  for shadow memory; merged 2026-10-26, not released yet). Kani's CBMC pin must move to that
  release before merging. Re-measure on stock CBMC which aliasing tests still need `fixme`.

## Blind spots (reported as inconclusive, never as verified)

1. `&self` methods called through `&dyn Trait`: the tag of the receiver is not carried through
   the vtable call. Decision 2026-10-30 (option a): inconclusive for the first release; carry the
   concrete type later.
   Ch6 `non_null_check_from_raw_part_trait` is this case, not a metadata problem: reduction in
   `expensive/ch6-rawpart/r.rs`. A bare `t.get_value()` on `t: &dyn SampleTrait` is
   inconclusive; `NonNull::from_raw_parts` with trait metadata followed by a field read
   verifies. Any `&self` method call through `&dyn` is inconclusive, so this blind spot will
   be common in real crates.
2. (Merged into 1.)
3. `any_alias` / follow-up of #4958: values created by `kani::any` that hold pointers carry no
   tags.

4. `Debug`/`Display` impls under autoharness are inconclusive: `core::fmt` stores the
   reference type-erased with a function pointer (`rt::Argument::new_display`), transmutes
   references (`Arguments::new`), and calls `fmt` through that function pointer. Needs tags
   through transmutes of pointer-like values and through function-pointer calls. Repro:
   `autoharness-init/v14`.

## Upstream bugs found along the way (not filed; ask first)

1. `-Z uninit-checks` with autoharness misses UB: the automatic harness body is the
   `automatic_harness` intrinsic, which `is_harness` (check_uninit/ptr_uninit/mod.rs) doesn't
   recognize, so the uninit tracking isn't initialized for it. A heap read of uninitialized
   memory reports UB with `#[kani::proof]` and VERIFIES under autoharness, on main's code
   (c5e65fdfc). Repro: `autoharness-init/uninit`. The same bug in the aliasing checks was fixed
   on aliasing-core in feb384f2e.

## Stage 12 items (not done)

1. Tags through function pointers: calls through `fn` pointers push callee 0 (no tag transfer).
2. Multi-element copy transfer: copying many pointer-holding elements (copy intrinsics with
   count > 1) bumps the object epoch instead of moving tags element by element.
3. Kani UX: after CBMC runs out of memory or is killed, unresolved checks are shown as failed.
   They should be shown as undetermined (ask before filing; it affects all of Kani, not only
   the aliasing checks).
4. A test that the aliasing library never calls instrumented code (the `Range::contains`
   recursion in `aliasing_drop_tag`, fixed in 4d3d2bf14, was this bug).

## Cost (not soundness)

1. Ch13 (CStr, verify-rust-std PR #638): all harnesses run out of 16 GB with 32-byte inputs. The
   reduction verifies at 12 bytes (767 s, 4.4 GB) and runs out of 6 GB at 16 bytes; without checks
   it takes 7 s. Symbolic tag counts after loops with nondeterministic trip counts. To tackle
   together with Ch26.
2. Ch26 (Rc, PR #582): the compiler runs out of memory on 1332 harnesses at once; needs batching.
3. Ch6 `check_add` and `check_read_unaligned` time out at 900 s.

## Filed 2026-11-06 (base Kani, found by the extended Miri corpus; reproducers in kani-issues/)

- #5128 alignment check dropped with `-Cdebug-assertions=no`
- #5129 misaligned accesses that depend on allocation placement are missed (CBMC over-aligns)
- #5130 compiler panic on async closures (rustc_public)
- #5131 compiler panic on explicit tail calls (`become`)
- #5132 compiler crashes on two `custom_mir` programs
- Not filed, already open: #5101 (HashMap/RandomState AnonConst ICE)
