// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Loops and recursion in footprint proofs: the stub theorem from any configuration a proof's
//! instance reaches, with the end check carried over (`theorem_stub_reachable`); recursion by induction on the
//! depth of the real execution (`theorem_rec_sound`); the head of a loop that carries pointers
//! admits every reachable head state (`theorem_loop_head_complete`); after such a head, wildcard accesses fail
//! closed and exposures never stop the run (`theorem_loop_head_wildcard`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_stub::{SMon, SPtr, Own, SOut, Cfg, Stmt, Ch, get, sstep, run, failed, kani_fails,
    init_cfg, Call, Entry, seg_e, seg_a, seg_f, seg_p, call_body, call_stub, call_wf, proof_ok,
    proof_inst_ok, havoc_ok, pbody, endcheck, nos, mk, cinv, rel, srel, stmts_ok, prot_closed,
    no_retag, dom, lemma_dom_trans, lemma_run_inv, lemma_run_noretag, lemma_run_append,
    lemma_prot_closed, theorem_stub_sound, args_known, mon_ok, sn_ok};
use crate::watched_stub_own_call::{seg_g, call_stub_g, cont_fin, theorem_call_cont_fin, theorem_nested};
use crate::watched_stub::{ptr_ok, env_ok, anc_inv, lemma_get_ok, lemma_run_slots, lemma_step_inv,
    sfill, body_unprot};
use crate::watched_stub_kcode::{KCfg, KOut, kstep_st, krun, kcorr, kst_oks, mchs, lemma_krun_corr};
use crate::watched_stub::{sapply, SOut2, stmt_ok};

verus! {

// =============================================================================================
// Part 1. A stub from any configuration a proof's instance reaches (`theorem_stub_reachable`)
// =============================================================================================

/// **From any configuration a proof's instance reaches** (any state of the havoc, `havoc_ok`, after
/// any run of the body's events), a call of a function whose footprint proof passed is replaced by
/// its stub with the gate: a failure of the call with the body (or of what follows it) is a failure
/// with the stub in some instance; if neither fails, the two configurations after the call (and
/// after what follows) are related, a slot dead only where it was free at the call. The hypotheses
/// of `theorem_call_cont_fin` hold at every such configuration: the invariant (`cinv`) from the
/// havoc's, and no slot at memory the inner body allocates.
pub proof fn theorem_stub_reachable(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, ko: Call, fo: bool,
    c0: Cfg, pre: Seq<Stmt>, chp: Seq<Ch>, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        havoc_ok(ko, c0, fo),
        run(c0, pre, chp) is Ok,
        call_wf(k, body, pv),
        proof_ok(k, body, fresh),
        prot_closed(body),
        stmts_ok(cont, pv),
        fresh ==> (fo && no_retag(pre)),
        chs.len() == call_body(k, body).len() + cont.len(),
    ensures
        exists|chs2: Seq<Ch>| #[trigger] cont_fin(k, body, pv, run(c0, pre, chp)->Ok_0, cont, chs,
            chs2),
{
    assert(cinv(c0));
    lemma_run_inv(c0, pre, chp);
    if fresh {
        lemma_run_noretag(c0, pre, chp, chp);
    }
    lemma_prot_closed(body);
    theorem_call_cont_fin(k, body, fresh, pv, run(c0, pre, chp)->Ok_0, cont, chs);
}

/// **The end check carries over.** Where the stub's configuration and the body's are related and
/// a slot filled at the outer snapshot is clean, the outer end check of the run with the stub
/// (`dom(sim, stub's node)`) gives it for the run with the body: the stub's node is at or below
/// the body's (`srel`), and `dom` is transitive.
pub proof fn lemma_endcheck_transfer(m1: SMon, sim: SMon, b: Cfg, s: Cfg, dw: bool, dt: bool,
    pv: ISet<nat>)
    requires
        rel(b, s, dw, dt, pv),
        endcheck(m1, sim, s.m),
        mon_ok(sim),
        m1.w is Some ==> (!dw && sim.w is Some && s.m.w is Some),
        m1.t is Some ==> (!dt && sim.t is Some && s.m.t is Some),
    ensures endcheck(m1, sim, b.m),
{
    if m1.w is Some {
        lemma_dom_trans(sim.w->Some_0, s.m.w->Some_0, b.m.w->Some_0);
    }
    if m1.t is Some {
        lemma_dom_trans(sim.t->Some_0, s.m.t->Some_0, b.m.t->Some_0);
    }
}

// =============================================================================================
// Part 2. Recursion, by induction on the depth of the real execution
// =============================================================================================
//
// One real execution of a recursive function with a footprint: frame `n` is called with the shape
// `kf(n)` (frame 0 by the caller); on the execution's path its body is `pre(n)`, the inner call of
// frame `n + 1` (shape `kf(n + 1)`, from frame `n`'s variables), then `cont(n)`, or, where it
// does not recurse, `base(n)`. The proof of a recursive function runs the body once from the most
// general caller, with each inner call a footprint stub (its entry retags and protector ends, the
// footprint's events against the proof's state, the gate's tag check: `call_stub_g`); the
// gate's mark is not part of the obligation. Frames are linear (one inner call per frame on the
// path); several inner calls in one frame are the same step applied once per call.

/// Frame `n`'s body with the recursion unfolded `d` times: the real execution's body of frame `n`,
/// in which frame `n + d` does not recurse.
pub open spec fn unf(kf: spec_fn(nat) -> Call, pre: spec_fn(nat) -> Seq<Stmt>, cont: spec_fn(
    nat) -> Seq<Stmt>, base: spec_fn(nat) -> Seq<Stmt>, n: nat, d: nat) -> Seq<Stmt>
    decreases d,
{
    if d == 0 {
        base(n)
    } else {
        pre(n) + (call_body(kf(n + 1), unf(kf, pre, cont, base, n + 1, (d - 1) as nat)) + cont(n))
    }
}

/// The body the proof of a recursive function checks for frame `n`'s call: its inner call is the
/// stub.
pub open spec fn body_stub(kf: spec_fn(nat) -> Call, pre: spec_fn(nat) -> Seq<Stmt>, cont: spec_fn(
    nat) -> Seq<Stmt>, n: nat) -> Seq<Stmt> {
    pre(n) + (call_stub_g(kf(n + 1)) + cont(n))
}

/// The shape conditions at frame `m`, whose inner body is unfolded `e` times (`theorem_nested`'s,
/// which the instrumentation's frames meet: each frame's variables are its own, its protectors
/// close before it returns, the outer frame's `outs` hold what the inner frames write; memory the
/// inner body allocates is memory the outer body allocates, and no retag before the inner call
/// reaches it).
pub open spec fn level_ok(kf: spec_fn(nat) -> Call, pre: spec_fn(nat) -> Seq<Stmt>, cont: spec_fn(
    nat) -> Seq<Stmt>, base: spec_fn(nat) -> Seq<Stmt>, fr: spec_fn(nat) -> bool, pv: spec_fn(nat)
    -> ISet<nat>, pvo: spec_fn(nat) -> ISet<nat>, m: nat, e: nat) -> bool {
    let bi = unf(kf, pre, cont, base, m + 1, e);
    &&& call_wf(kf(m + 1), bi, pv(m))
    &&& crate::watched_stub::no_frees(kf(m + 1))
    &&& prot_closed(bi)
    &&& stmts_ok(cont(m), pv(m))
    &&& fr(m + 1) ==> fr(m)
    &&& fr(m + 1) ==> (no_retag(seg_e(kf(m))) && no_retag(pre(m)))
    &&& call_wf(kf(m), body_stub(kf, pre, cont, m), pvo(m))
}

/// **Recursion is sound by induction on depth.** If the proof with inner stubs passed for every
/// frame's call (`proof_ok` of the body with its inner call stubbed, and of the body where it does
/// not recurse) and the frames meet the shape conditions, the real body of every depth meets the
/// footprint's obligation. The step is `theorem_nested`: the induction hypothesis is the inner
/// frame's obligation, `theorem_call_cont_fin` (from the configuration the outer instance reaches
/// at the inner call) replaces the inner body by its stub with the failure transfer and the
/// relation, and the outer end check carries over by transitivity.
pub proof fn theorem_rec_sound(kf: spec_fn(nat) -> Call, pre: spec_fn(nat) -> Seq<Stmt>,
    cont: spec_fn(nat) -> Seq<Stmt>, base: spec_fn(nat) -> Seq<Stmt>, fr: spec_fn(nat) -> bool,
    pv: spec_fn(nat) -> ISet<nat>, pvo: spec_fn(nat) -> ISet<nat>, n: nat, d: nat)
    requires
        forall|m: nat| n <= m < n + d ==> #[trigger] proof_ok(kf(m), body_stub(kf, pre, cont, m), fr(
            m)),
        proof_ok(kf(n + d), base(n + d), fr(n + d)),
        forall|m: nat| n <= m < n + d ==> #[trigger] level_ok(kf, pre, cont, base, fr, pv, pvo, m, (n
            + d - m - 1) as nat),
    ensures proof_ok(kf(n), unf(kf, pre, cont, base, n, d), fr(n)),
    decreases d,
{
    if d > 0 {
        assert forall|m: nat| n + 1 <= m < (n + 1) + (d - 1) implies #[trigger] level_ok(kf, pre,
            cont, base, fr, pv, pvo, m, ((n + 1) + (d - 1) as nat - m - 1) as nat) by {
            assert(level_ok(kf, pre, cont, base, fr, pv, pvo, m, (n + d - m - 1) as nat));
        }
        assert(n + 1 + (d - 1) as nat == n + d);
        theorem_rec_sound(kf, pre, cont, base, fr, pv, pvo, n + 1, (d - 1) as nat);
        assert(proof_ok(kf(n), body_stub(kf, pre, cont, n), fr(n)));
        assert(level_ok(kf, pre, cont, base, fr, pv, pvo, n, (n + d - n - 1) as nat));
        assert((n + d - n - 1) as nat == (d - 1) as nat);
        theorem_nested(kf(n), kf(n + 1), unf(kf, pre, cont, base, n + 1, (d - 1) as nat), fr(n + 1),
            fr(n), pv(n), pvo(n), pre(n), cont(n));
    }
}

/// **The stub of a recursive function is sound at every call**: `theorem_stub_sound` with the
/// obligation `theorem_rec_sound` proves for the real body of the execution's depth `d`. A program
/// with the real call (`kf(0)`, the body unfolded `d` times) that fails in some instance has an
/// instance of the program with the stub that fails as Kani reports a failure.
pub proof fn theorem_rec_stub_sound(kf: spec_fn(nat) -> Call, pre: spec_fn(nat) -> Seq<Stmt>,
    cont: spec_fn(nat) -> Seq<Stmt>, base: spec_fn(nat) -> Seq<Stmt>, fr: spec_fn(nat) -> bool,
    pv: spec_fn(nat) -> ISet<nat>, pvo: spec_fn(nat) -> ISet<nat>, d: nat, pvh: ISet<nat>,
    hpre: Seq<Stmt>, hcont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        forall|m: nat| m < d ==> #[trigger] proof_ok(kf(m), body_stub(kf, pre, cont, m), fr(m)),
        proof_ok(kf(d), base(d), fr(d)),
        forall|m: nat| m < d ==> #[trigger] level_ok(kf, pre, cont, base, fr, pv, pvo, m, (d - m - 1)
            as nat),
        call_wf(kf(0), unf(kf, pre, cont, base, 0, d), pvh),
        prot_closed(unf(kf, pre, cont, base, 0, d)),
        stmts_ok(hcont, pvh),
        chs.len() == hpre.len() + call_body(kf(0), unf(kf, pre, cont, base, 0, d)).len()
            + hcont.len(),
        failed(run(init_cfg(), hpre + (call_body(kf(0), unf(kf, pre, cont, base, 0, d)) + hcont),
            chs)),
        run(init_cfg(), hpre, chs.subrange(0, hpre.len() as int)) is Ok ==> ({
            let c = run(init_cfg(), hpre, chs.subrange(0, hpre.len() as int))->Ok_0;
            args_known(kf(0), c) && (fr(0) ==> (c.m.w is None && c.m.t is None))
        }),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == hpre.len() + call_stub(kf(0)).len() + hcont.len()
            && kani_fails(#[trigger] run(init_cfg(), hpre + (call_stub(kf(0)) + hcont), chs2)),
{
    assert forall|m: nat| 0 <= m < 0 + d implies #[trigger] proof_ok(kf(m), body_stub(kf, pre, cont, m),
        fr(m)) by {}
    assert forall|m: nat| 0 <= m < 0 + d implies #[trigger] level_ok(kf, pre, cont, base, fr, pv, pvo, m,
        (0 + d - m - 1) as nat) by {}
    theorem_rec_sound(kf, pre, cont, base, fr, pv, pvo, 0, d);
    theorem_stub_sound(kf(0), unf(kf, pre, cont, base, 0, d), fr(0), pvh, hpre, hcont, chs);
}

// ---------------------------------------------------------------------------------------------
// Recursion with two inner calls per frame (tree recursion)
// ---------------------------------------------------------------------------------------------
//
// Frames are the nodes of a binary tree in heap order: frame `p`'s inner calls are frames
// `2p + 1` and `2p + 2`. On the execution's path, frame `p` that recurses runs `pre(p)`, the call
// of its left child, `mid(p)`, the call of its right child, `cont(p)`; one that does not
// (`leaf(p)`) runs `base(p)`. With more inner calls per frame the step is the same, applied once
// per call.

pub open spec fn lt(p: nat) -> nat {
    2 * p + 1
}

pub open spec fn rt(p: nat) -> nat {
    2 * p + 2
}

/// Frame `p`'s body with the recursion unfolded `d` times (at depth 0 every frame runs its base
/// body: the real execution's body is the unfolding to its height).
pub open spec fn unf2(kf: spec_fn(nat) -> Call, pre: spec_fn(nat) -> Seq<Stmt>, mid: spec_fn(nat)
    -> Seq<Stmt>, cont: spec_fn(nat) -> Seq<Stmt>, base: spec_fn(nat) -> Seq<Stmt>, leaf: spec_fn(nat)
    -> bool, p: nat, d: nat) -> Seq<Stmt>
    decreases d,
{
    if d == 0 || leaf(p) {
        base(p)
    } else {
        pre(p) + (call_body(kf(lt(p)), unf2(kf, pre, mid, cont, base, leaf, lt(p), (d - 1) as nat))
            + (mid(p) + (call_body(kf(rt(p)), unf2(kf, pre, mid, cont, base, leaf, rt(p), (d - 1)
            as nat)) + cont(p))))
    }
}

/// The body the proof with inner stubs checks for frame `p`'s call where it recurses: both inner
/// calls stubbed.
pub open spec fn stub2(kf: spec_fn(nat) -> Call, pre: spec_fn(nat) -> Seq<Stmt>, mid: spec_fn(nat)
    -> Seq<Stmt>, cont: spec_fn(nat) -> Seq<Stmt>, p: nat) -> Seq<Stmt> {
    pre(p) + (call_stub_g(kf(lt(p))) + (mid(p) + (call_stub_g(kf(rt(p))) + cont(p))))
}

/// `theorem_nested`'s shape conditions for the two replacements at frame `p`, its children
/// unfolded `e` times: first the right call (its prefix the left stub), then the left (its rest the
/// right body).
pub open spec fn level2_ok(kf: spec_fn(nat) -> Call, pre: spec_fn(nat) -> Seq<Stmt>, mid: spec_fn(nat)
    -> Seq<Stmt>, cont: spec_fn(nat) -> Seq<Stmt>, base: spec_fn(nat) -> Seq<Stmt>, leaf: spec_fn(nat)
    -> bool, fr: spec_fn(nat) -> bool, pv: ISet<nat>, pvo: ISet<nat>, p: nat, e: nat) -> bool {
    let bl = unf2(kf, pre, mid, cont, base, leaf, lt(p), e);
    let br = unf2(kf, pre, mid, cont, base, leaf, rt(p), e);
    let sl = call_stub_g(kf(lt(p)));
    let rb = call_body(kf(rt(p)), br);
    &&& call_wf(kf(rt(p)), br, pv)
    &&& crate::watched_stub::no_frees(kf(rt(p)))
    &&& crate::watched_stub::no_frees(kf(lt(p)))
    &&& prot_closed(br)
    &&& stmts_ok(cont(p), pv)
    &&& fr(rt(p)) ==> fr(p)
    &&& fr(rt(p)) ==> (no_retag(seg_e(kf(p))) && no_retag(pre(p) + (sl + mid(p))))
    &&& call_wf(kf(p), (pre(p) + (sl + mid(p))) + (call_stub_g(kf(rt(p))) + cont(p)), pvo)
    &&& call_wf(kf(lt(p)), bl, pv)
    &&& prot_closed(bl)
    &&& stmts_ok(mid(p) + (rb + cont(p)), pv)
    &&& fr(lt(p)) ==> fr(p)
    &&& fr(lt(p)) ==> (no_retag(seg_e(kf(p))) && no_retag(pre(p)))
    &&& call_wf(kf(p), pre(p) + (sl + (mid(p) + (rb + cont(p)))), pvo)
}

/// **The induction for tree recursion.** If the proof with inner stubs passed for every frame's
/// call (`proof_ok` of the body with both inner calls stubbed where the frame recurses, and of its
/// base body), and the frames meet the shape conditions, every frame's body unfolded to any depth
/// meets the footprint's obligation: the real body of a tree recursion, whatever the depths of its
/// branches.
pub proof fn theorem_rec_tree2(kf: spec_fn(nat) -> Call, pre: spec_fn(nat) -> Seq<Stmt>, mid: spec_fn(
    nat) -> Seq<Stmt>, cont: spec_fn(nat) -> Seq<Stmt>, base: spec_fn(nat) -> Seq<Stmt>, leaf: spec_fn(
    nat) -> bool, fr: spec_fn(nat) -> bool, pv: ISet<nat>, pvo: ISet<nat>, p: nat, d: nat)
    requires
        forall|x: nat| #[trigger] proof_ok(kf(x), base(x), fr(x)),
        forall|x: nat| !leaf(x) ==> #[trigger] proof_ok(kf(x), stub2(kf, pre, mid, cont, x), fr(x)),
        forall|x: nat, e: nat| !leaf(x) ==> #[trigger] level2_ok(kf, pre, mid, cont, base, leaf, fr,
            pv, pvo, x, e),
    ensures proof_ok(kf(p), unf2(kf, pre, mid, cont, base, leaf, p, d), fr(p)),
    decreases d,
{
    if d == 0 || leaf(p) {
        assert(proof_ok(kf(p), base(p), fr(p)));
    } else {
        let e = (d - 1) as nat;
        let bl = unf2(kf, pre, mid, cont, base, leaf, lt(p), e);
        let br = unf2(kf, pre, mid, cont, base, leaf, rt(p), e);
        let sl = call_stub_g(kf(lt(p)));
        let sr = call_stub_g(kf(rt(p)));
        let lb = call_body(kf(lt(p)), bl);
        let rb = call_body(kf(rt(p)), br);
        theorem_rec_tree2(kf, pre, mid, cont, base, leaf, fr, pv, pvo, lt(p), e);
        theorem_rec_tree2(kf, pre, mid, cont, base, leaf, fr, pv, pvo, rt(p), e);
        assert(level2_ok(kf, pre, mid, cont, base, leaf, fr, pv, pvo, p, e));
        assert(proof_ok(kf(p), stub2(kf, pre, mid, cont, p), fr(p)));
        // The right call first: its prefix holds the left stub.
        let pa = pre(p) + (sl + mid(p));
        assert(stub2(kf, pre, mid, cont, p) =~= pa + (sr + cont(p)));
        theorem_nested(kf(p), kf(rt(p)), br, fr(rt(p)), fr(p), pv, pvo, pa, cont(p));
        // Then the left call: its rest holds the right body.
        assert(pa + (rb + cont(p)) =~= pre(p) + (sl + (mid(p) + (rb + cont(p)))));
        theorem_nested(kf(p), kf(lt(p)), bl, fr(lt(p)), fr(p), pv, pvo, pre(p), mid(p) + (rb + cont(
            p)));
        assert(unf2(kf, pre, mid, cont, base, leaf, p, d) =~= pre(p) + (lb + (mid(p) + (rb + cont(
            p)))));
    }
}

// ---------------------------------------------------------------------------------------------
// `outs` that depend on the depth
// ---------------------------------------------------------------------------------------------
//
// `level_ok` asks an inner call's shape to list in `outs` every variable its unfolded body writes,
// the deeper frames' included, so the shapes depend on the execution's depth. The proof with inner
// stubs stubs the inner call with only its own effects forgotten. The extra forgets are of
// variables that the rest of the frame never reads, and change nothing there: the proof with the
// inner call's own `outs` gives the obligation with any larger `outs` (`lemma_outs_ext`).

/// A statement reads `v`'s pointer (its tag or whether it is known).
pub open spec fn reads_v(st: Stmt, v: nat) -> bool {
    crate::watched_stub::st_reads(st, v) || (st matches Stmt::Check { v: x, .. } && x == v)
}

pub open spec fn reads_none(ss: Seq<Stmt>, x: Seq<nat>) -> bool {
    forall|i: int, j: int| 0 <= i < ss.len() && 0 <= j < x.len() ==> !#[trigger] reads_v(ss[i], x[j])
}

/// Two configurations with the same monitor and the same pointers outside `x`.
pub open spec fn agree_out(a: Cfg, b: Cfg, x: Seq<nat>) -> bool {
    &&& a.m == b.m
    &&& forall|v: nat| !x.contains(v) ==> #[trigger] get(a.env, v) == get(b.env, v)
}

pub proof fn lemma_agree_step(a: Cfg, b: Cfg, x: Seq<nat>, st: Stmt, ch: Ch)
    requires
        agree_out(a, b, x),
        forall|j: int| 0 <= j < x.len() ==> !#[trigger] reads_v(st, x[j]),
    ensures
        sstep(a, st, ch) is Ok == sstep(b, st, ch) is Ok,
        !(sstep(a, st, ch) is Ok) ==> sstep(a, st, ch) == sstep(b, st, ch),
        sstep(a, st, ch) is Ok ==> agree_out(sstep(a, st, ch)->Ok_0, sstep(b, st, ch)->Ok_0, x),
{
    match st {
        Stmt::Acc { v, .. } | Stmt::End { v } | Stmt::Dealloc { v } | Stmt::Check { v, .. } => {
            if x.contains(v) {
                let j = choose|j: int| 0 <= j < x.len() && x[j] == v;
                assert(!reads_v(st, x[j]));
            }
            assert(get(a.env, v) == get(b.env, v));
            if let SOut::Ok(a2) = sstep(a, st, ch) {
                let b2 = sstep(b, st, ch)->Ok_0;
                assert(a2.env == a.env && b2.env == b.env);
            }
        },
        Stmt::Retag { dst, src, .. } | Stmt::Copy { dst, src } | Stmt::Pass { dst, src }
        | Stmt::Keep { dst, src, .. } => {
            if x.contains(src) {
                let j = choose|j: int| 0 <= j < x.len() && x[j] == src;
                assert(!reads_v(st, x[j]));
            }
            assert(get(a.env, src) == get(b.env, src));
            if let SOut::Ok(a2) = sstep(a, st, ch) {
                let b2 = sstep(b, st, ch)->Ok_0;
                assert(a2.m == b2.m);
                assert(get(a2.env, dst) == get(b2.env, dst));
                assert forall|v: nat| !x.contains(v) implies #[trigger] get(a2.env, v) == get(b2.env, v)
                    by {
                    if v != dst {
                        assert(get(a2.env, v) == get(a.env, v));
                        assert(get(b2.env, v) == get(b.env, v));
                    }
                }
            }
        },
        Stmt::Forget { dst } | Stmt::Root { dst } => {
            let a2 = sstep(a, st, ch)->Ok_0;
            let b2 = sstep(b, st, ch)->Ok_0;
            assert forall|v: nat| !x.contains(v) implies #[trigger] get(a2.env, v) == get(b2.env, v) by {
                if v != dst {
                    assert(get(a2.env, v) == get(a.env, v));
                    assert(get(b2.env, v) == get(b.env, v));
                }
            }
        },
        _ => {},
    }
}

pub proof fn lemma_agree_run(a: Cfg, b: Cfg, x: Seq<nat>, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires agree_out(a, b, x), reads_none(ss, x),
    ensures
        run(a, ss, chs) is Ok == run(b, ss, chs) is Ok,
        !(run(a, ss, chs) is Ok) ==> run(a, ss, chs) == run(b, ss, chs),
        run(a, ss, chs) is Ok ==> run(a, ss, chs)->Ok_0.m == run(b, ss, chs)->Ok_0.m,
    decreases ss.len(),
{
    if ss.len() > 0 {
        assert forall|j: int| 0 <= j < x.len() implies !#[trigger] reads_v(ss[0], x[j]) by {}
        lemma_agree_step(a, b, x, ss[0], chs[0]);
        if let SOut::Ok(a2) = sstep(a, ss[0], chs[0]) {
            assert(reads_none(ss.drop_first(), x)) by {
                assert forall|i: int, j: int| 0 <= i < ss.drop_first().len() && 0 <= j < x.len()
                    implies !#[trigger] reads_v(ss.drop_first()[i], x[j]) by {
                    assert(ss.drop_first()[i] == ss[i + 1]);
                }
            }
            lemma_agree_run(a2, sstep(b, ss[0], chs[0])->Ok_0, x, ss.drop_first(), chs.drop_first());
        }
    }
}

/// Forgetting the variables `x` gives a configuration that agrees outside `x`.
pub proof fn lemma_forgets_agree(c: Cfg, x: Seq<nat>, chs: Seq<Ch>)
    ensures ({
        let fs = Seq::new(x.len(), |j: int| Stmt::Forget { dst: x[j] });
        &&& run(c, fs, chs) is Ok
        &&& agree_out(c, run(c, fs, chs)->Ok_0, x)
    }),
    decreases x.len(),
{
    let fs = Seq::new(x.len(), |j: int| Stmt::Forget { dst: x[j] });
    if x.len() > 0 {
        let c2 = sstep(c, fs[0], chs[0])->Ok_0;
        let x2 = x.drop_first();
        assert(fs.drop_first() =~= Seq::new(x2.len(), |j: int| Stmt::Forget { dst: x2[j] }));
        lemma_forgets_agree(c2, x2, chs.drop_first());
        let c3 = run(c2, fs.drop_first(), chs.drop_first())->Ok_0;
        assert forall|v: nat| !x.contains(v) implies #[trigger] get(c.env, v) == get(c3.env, v) by {
            assert(x.contains(x[0]));
            assert(v != x[0]);
            if x2.contains(v) {
                let j = choose|j: int| 0 <= j < x2.len() && x2[j] == v;
                assert(x[j + 1] == v);
                assert(x.contains(v));
            }
            assert(get(c2.env, v) == get(c.env, v));
            assert(get(c2.env, v) == get(c3.env, v));
        }
    }
}

/// One instance: the body with the extra forgets runs as the body without them.
#[verifier::spinoff_prover]
pub proof fn lemma_outs_ext_inst(ko: Call, ki: Call, x: Seq<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>,
    f: bool, c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>)
    requires
        reads_none(pbody(seg_p(ki) + cont, f), x),
        chb.len() == (pre + (call_stub_g(Call { outs: ki.outs + x, ..ki }) + cont)).len(),
        ({
            let q1 = pre + (seg_g(ki) + (seg_e(ki) + seg_a(ki) + seg_f(ki)));
            let n1 = q1.len() as int;
            let nx = x.len() as int;
            proof_inst_ok(ko, pre + (call_stub_g(ki) + cont), f, c0, che, chb.subrange(0, n1)
                + chb.subrange(n1 + nx, chb.len() as int))
        }),
    ensures proof_inst_ok(ko, pre + (call_stub_g(Call { outs: ki.outs + x, ..ki }) + cont), f, c0, che,
        chb),
{
    let kx = Call { outs: ki.outs + x, ..ki };
    let fx = Seq::new(x.len(), |j: int| Stmt::Forget { dst: x[j] });
    let q1 = pre + (seg_g(ki) + (seg_e(ki) + seg_a(ki) + seg_f(ki)));
    let q2 = seg_p(ki) + cont;
    let n1 = q1.len() as int;
    let nx = x.len() as int;
    assert(seg_f(kx) =~= seg_f(ki) + fx);
    assert(seg_g(kx) =~= seg_g(ki));
    assert(seg_e(kx) =~= seg_e(ki));
    assert(seg_a(kx) =~= seg_a(ki));
    assert(seg_p(kx) =~= seg_p(ki));
    let bx = pre + (call_stub_g(kx) + cont);
    let bm = pre + (call_stub_g(ki) + cont);
    assert(bx =~= q1 + (fx + q2));
    assert(bm =~= q1 + q2);
    crate::watched_stub_own_call::lemma_pbody_add(q1, fx + q2, f);
    crate::watched_stub_own_call::lemma_pbody_add(fx, q2, f);
    crate::watched_stub_own_call::lemma_pbody_add(q1, q2, f);
    assert(pbody(fx, f) =~= fx);
    let ch1 = chb.subrange(0, n1);
    let chx = chb.subrange(n1, n1 + nx);
    let ch2 = chb.subrange(n1 + nx, chb.len() as int);
    assert(chb =~= ch1 + (chx + ch2));
    if let SOut::Ok(c1) = run(c0, seg_e(ko), che) {
        lemma_run_append(c1, pbody(q1, f), pbody(fx, f) + pbody(q2, f), ch1, chx + ch2);
        lemma_run_append(c1, pbody(q1, f), pbody(q2, f), ch1, ch2);
        if let SOut::Ok(d) = run(c1, pbody(q1, f), ch1) {
            lemma_run_append(d, fx, pbody(q2, f), chx, ch2);
            lemma_forgets_agree(d, x, chx);
            let d2 = run(d, fx, chx)->Ok_0;
            lemma_agree_run(d, d2, x, pbody(q2, f), ch2);
        }
    }
}

/// **The inner stub may forget more.** If the proof passed with the inner stub forgetting `ki`'s
/// `outs`, it passes with any larger `outs` (`ki.outs + x`) whose extra variables nothing after the
/// stub's havoc reads (its protector ends and the rest of the frame): the deeper frames' variables
/// that `level_ok`'s shapes list.
pub proof fn lemma_outs_ext(ko: Call, ki: Call, x: Seq<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>, f: bool)
    requires
        proof_ok(ko, pre + (call_stub_g(ki) + cont), f),
        reads_none(pbody(seg_p(ki) + cont, f), x),
    ensures proof_ok(ko, pre + (call_stub_g(Call { outs: ki.outs + x, ..ki }) + cont), f),
{
    let kx = Call { outs: ki.outs + x, ..ki };
    let bx = pre + (call_stub_g(kx) + cont);
    let bm = pre + (call_stub_g(ki) + cont);
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(ko, c0, f) && che.len() == ko.cv.len()
        && chb.len() == bx.len() implies #[trigger] proof_inst_ok(ko, bx, f, c0, che, chb) by {
        let q1 = pre + (seg_g(ki) + (seg_e(ki) + seg_a(ki) + seg_f(ki)));
        let n1 = q1.len() as int;
        let nx = x.len() as int;
        let chm = chb.subrange(0, n1) + chb.subrange(n1 + nx, chb.len() as int);
        assert(seg_f(kx).len() == seg_f(ki).len() + x.len());
        assert(bx.len() == bm.len() + x.len()) by {
            assert(seg_g(kx).len() == seg_g(ki).len());
            assert(seg_e(kx).len() == seg_e(ki).len());
            assert(seg_a(kx).len() == seg_a(ki).len());
            assert(seg_p(kx).len() == seg_p(ki).len());
        }
        assert(q1.len() + x.len() <= bx.len());
        assert(chm.len() == bm.len());
        assert(proof_inst_ok(ko, bm, f, c0, che, chm));
        lemma_outs_ext_inst(ko, ki, x, pre, cont, f, c0, che, chb);
    }
}

/// A call shape's own `outs` do not matter to its proof (they are the stub's havoc, at its use).
pub proof fn lemma_proof_ok_outs(k: Call, o: Seq<nat>, body: Seq<Stmt>, f: bool)
    ensures proof_ok(k, body, f) == proof_ok(Call { outs: o, ..k }, body, f),
{
    let k2 = Call { outs: o, ..k };
    assert(seg_e(k2) =~= seg_e(k));
    assert(seg_a(k2) =~= seg_a(k));
    if proof_ok(k, body, f) {
        assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(k2, c0, f) && che.len()
            == k2.cv.len() && chb.len() == body.len() implies #[trigger] proof_inst_ok(k2, body, f, c0,
            che, chb) by {
            assert(havoc_ok(k, c0, f));
            assert(proof_inst_ok(k, body, f, c0, che, chb));
        }
    }
    if proof_ok(k2, body, f) {
        assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(k, c0, f) && che.len()
            == k.cv.len() && chb.len() == body.len() implies #[trigger] proof_inst_ok(k, body, f, c0,
            che, chb) by {
            assert(havoc_ok(k2, c0, f));
            assert(proof_inst_ok(k2, body, f, c0, che, chb));
        }
    }
}

// =============================================================================================
// Part 3. The head of a loop that carries pointers admits every reachable head state
// =============================================================================================
//
// A loop with a contract, entered at `ce`, whose carried pointers (the pointer locals the loop
// assigns, live at the head) are the variables `cr`. The roots relation gives each slot filled at
// entry a node (`rr`, assumed at the head and checked at the latch); a slot free at entry stays
// free, except that the head may fill `W` with an unprotected node (one an earlier iteration
// filled); the tag havoc gives each carried pointer a tag the checks know,
// consistent with the head's slots; every other pointer has its tag from the entry or the
// unknown tag (`SetTags`, `ForgetAll`).

/// The head's choices.
pub open spec fn head_ok(ce: Cfg, h: Cfg, rr: spec_fn(WNode, WNode) -> bool, cr: ISet<nat>) -> bool {
    &&& cinv(h)
    &&& ce.m.w is Some ==> (h.m.w is Some && rr(ce.m.w->Some_0, h.m.w->Some_0))
    &&& (ce.m.w is None && h.m.w is Some) ==> !h.m.w->Some_0.protected
    &&& ce.m.t is Some ==> (h.m.t is Some && rr(ce.m.t->Some_0, h.m.t->Some_0))
    &&& ce.m.t is None ==> h.m.t is None
    &&& (ce.m.w is Some && ce.m.t is Some) ==> (h.m.tw == ce.m.tw && h.m.wt == ce.m.wt)
    &&& ce.m.w is None ==> !h.m.wt
    &&& forall|v: nat| cr.contains(v) ==> (#[trigger] get(h.env, v)) is Tag
    &&& forall|v: nat| !cr.contains(v) ==> (#[trigger] get(h.env, v) == get(ce.env, v) || get(h.env,
        v) is Unknown)
}

/// `T`'s part of a pointer, dropped.
pub open spec fn drop_t_p(p: SPtr) -> SPtr {
    match p {
        SPtr::Tag { w, own, .. } => SPtr::Tag { w, t: false, own: if own is T { Own::No } else { own } },
        SPtr::Unknown => SPtr::Unknown,
    }
}

/// A real state at the head as the head sees it: where `T` was free at entry, it is dropped (a
/// violation of a tag an iteration put in `T` is one of the instance that puts it in `W`,
/// `lemma_w_witness`), with its bits; a carried pointer keeps its tag; another pointer keeps the
/// entry's tag where it still has it, and is unknown elsewhere.
pub open spec fn head_view(ce: Cfg, cn: Cfg, cr: ISet<nat>) -> Cfg {
    let m = if ce.m.t is None { SMon { t: None, tw: false, wt: false, ..cn.m } } else { cn.m };
    Cfg {
        m,
        env: Map::new(cn.env.dom().union(ce.env.dom()), |v: nat| if cr.contains(v) {
            if ce.m.t is None { drop_t_p(get(cn.env, v)) } else { get(cn.env, v) }
        } else if get(cn.env, v) == get(ce.env, v) {
            get(ce.env, v)
        } else {
            SPtr::Unknown
        }),
    }
}

/// A slot filled after the other one is not above it, for good.
pub proof fn lemma_run_wt(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires cinv(c), c.m.t is Some, !c.m.wt, run(c, ss, chs) is Ok,
    ensures !run(c, ss, chs)->Ok_0.m.wt,
    decreases ss.len(),
{
    if ss.len() > 0 {
        let st = ss[0];
        let ch = chs[0];
        lemma_step_inv(c, st, ch);
        let c2 = sstep(c, st, ch)->Ok_0;
        match st {
            Stmt::Retag { dst, src, g } => {
                if let SPtr::Tag { w, t, own } = get(c.env, src) {
                    if g.covers && !new_is_cell(g) {
                        crate::watched_stub::lemma_proj_acc(c.m, w, t, false);
                    }
                }
            },
            Stmt::Acc { v, wr } => {
                if let SPtr::Tag { w, t, own } = get(c.env, v) {
                    crate::watched_stub::lemma_proj_acc(c.m, w, t, wr);
                }
            },
            Stmt::Dealloc { v } => {
                if let SPtr::Tag { w, t, own } = get(c.env, v) {
                    crate::watched_stub::lemma_proj_acc(c.m, w, t, true);
                }
            },
            _ => {},
        }
        crate::watched_stub::lemma_step_slots(c, st, ch);
        assert(c2.m.t is Some);
        assert(!c2.m.wt);
        lemma_run_wt(c2, ss.drop_first(), chs.drop_first());
    }
}

/// **Every state a loop's real iterations reach at the head is one of the head's choices**, as the
/// head sees it, where the latch's checks hold (the roots relation of the slots filled at entry,
/// the `known` clause of the carried pointers). `ss` is the iterations run so far, whose protectors
/// close inside them (a protector created in a loop body belongs to a call that returns before the
/// latch). Zero iterations is the entry state, with `known` at entry.
pub proof fn theorem_loop_head_complete(ce: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>, rr: spec_fn(WNode, WNode) -> bool,
    cr: ISet<nat>)
    requires
        cinv(ce),
        prot_closed(ss),
        chs.len() == ss.len(),
        run(ce, ss, chs) is Ok,
        ce.m.w is Some ==> rr(ce.m.w->Some_0, run(ce, ss, chs)->Ok_0.m.w->Some_0),
        ce.m.t is Some ==> rr(ce.m.t->Some_0, run(ce, ss, chs)->Ok_0.m.t->Some_0),
        forall|v: nat| cr.contains(v) ==> (#[trigger] get(run(ce, ss, chs)->Ok_0.env, v)) is Tag,
    ensures head_ok(ce, head_view(ce, run(ce, ss, chs)->Ok_0, cr), rr, cr),
{
    let cn = run(ce, ss, chs)->Ok_0;
    let h = head_view(ce, cn, cr);
    lemma_run_inv(ce, ss, chs);
    lemma_run_slots(ce, ss, chs);
    lemma_prot_closed(ss);
    assert(body_unprot(ss));
    if ce.m.t is Some && !ce.m.wt {
        lemma_run_wt(ce, ss, chs);
    }
    assert forall|v: nat| h.env.dom().contains(v) implies ptr_ok(h.m, #[trigger] h.env[v]) by {
        lemma_get_ok(cn.m, cn.env, v);
        lemma_get_ok(ce.m, ce.env, v);
    }
    assert(cinv(h));
    assert(ce.m.w is Some ==> (h.m.w is Some && rr(ce.m.w->Some_0, h.m.w->Some_0)));
    assert(run(ce, ss, chs) is Ok);
    assert((ce.m.w is None && cn.m.w is Some) ==> !cn.m.w->Some_0.protected);
    assert((ce.m.w is None && h.m.w is Some) ==> !h.m.w->Some_0.protected);
    assert(ce.m.t is Some ==> (h.m.t is Some && rr(ce.m.t->Some_0, h.m.t->Some_0)));
    assert(ce.m.t is None ==> h.m.t is None);
    assert((ce.m.w is Some && ce.m.t is Some) ==> (h.m.tw == ce.m.tw && h.m.wt == ce.m.wt));
    assert(ce.m.w is None ==> !h.m.wt);
    assert forall|v: nat| cr.contains(v) implies (#[trigger] get(h.env, v)) is Tag by {
        assert(get(cn.env, v) is Tag);
        assert(cn.env.dom().contains(v));
    }
    assert forall|v: nat| !cr.contains(v) implies (#[trigger] get(h.env, v) == get(ce.env, v) || get(
        h.env, v) is Unknown) by {}
}

// =============================================================================================
// Part 4. Wildcard accesses after a loop head that havocked a carried tag
// =============================================================================================
//
// Once a head has havocked a carried tag, every wildcard access at the tracked byte fails
// as undecided, and an exposure that the run's slots cannot follow marks the state
// (`many_exposed`) instead of stopping the run: what `watched_fp_stub_begin` turns on after a
// stub (`fp_expose_stop`). In the code's model (`watched_stub_kcode.rs`) both are the `stubbed`
// flag; the head sets it.

/// With the flag set, the code's run never stops.
#[verifier::spinoff_prover]
pub proof fn lemma_krun_nostop(kc: KCfg, ss: Seq<Stmt>, chs: Seq<u8>)
    requires kc.stubbed, chs.len() == ss.len(),
    ensures !(krun(kc, ss, chs) is Stop),
    decreases ss.len(),
{
    if ss.len() > 0 {
        if let KOut::Ok(kc2) = kstep_st(kc, ss[0], chs[0]) {
            assert(kc2.stubbed);
            lemma_krun_nostop(kc2, ss.drop_first(), chs.drop_first());
        } else {
            assert(!(kstep_st(kc, ss[0], chs[0]) is Stop));
        }
    }
}

/// **Wildcard accesses after such a head** (the flag set): from a configuration of the code that
/// corresponds to one of the model's (`kcorr`), the code's run never stops at an exposure; where
/// the model's run fails as Kani reports (a wildcard access is undecided in the model), a check of
/// the code fails; where the model's run goes on, so does the code's, with the correspondence.
pub proof fn theorem_loop_head_wildcard(kc: KCfg, c: Cfg, pv: ISet<nat>, ss: Seq<Stmt>, chs: Seq<u8>)
    requires kcorr(kc, c, pv), kst_oks(ss, pv), chs.len() == ss.len(), kc.stubbed,
    ensures
        !(krun(kc, ss, chs) is Stop),
        kani_fails(run(c, ss, mchs(chs))) ==> krun(kc, ss, chs) is Fail,
        run(c, ss, mchs(chs)) is Ok ==> (krun(kc, ss, chs) is Ok && kcorr(krun(kc, ss, chs)->Ok_0,
            run(c, ss, mchs(chs))->Ok_0, pv)),
{
    lemma_krun_nostop(kc, ss, chs);
    lemma_krun_corr(kc, c, pv, ss, chs);
}

// =============================================================================================
// Part 5. The link to the latch checks: the real head states meet the latch's conditions
// =============================================================================================
//
// Kani's iteration runs from the head's choice, the real state as the head sees it
// (`head_view`): where `T` was free at entry and an iteration filled it, `T` and its bits are
// dropped. That `T` is unprotected at the head (its protector closed in its iteration). The
// relation `dt_rel` follows the real run `b` and Kani's `s` with `T` dropped.

pub open spec fn dt_rel(b: Cfg, s: Cfg, dw: bool, pv: ISet<nat>) -> bool {
    &&& cinv(b) && cinv(s)
    &&& b.m.t is Some && !b.m.t->Some_0.protected
    &&& s.m.t is None && !s.m.tw && !s.m.wt
    &&& (if dw { b.m.w is Some && crate::watched_stub::harmless(b.m.w->Some_0) && s.m.w is None } else {
        s.m.w == b.m.w })
    &&& forall|v: nat| #[trigger] get(s.env, v) == drop_t_p(get(b.env, v)) || get(s.env, v) is Unknown
    &&& forall|v: nat| dw && (#[trigger] get(s.env, v)) is Tag ==> crate::watched_stub::no_w(get(b.env,
        v))
    &&& forall|v: nat| pv.contains(v) && crate::watched_stub::is_own_w(#[trigger] get(b.env, v)) && !dw
        && b.m.w->Some_0.protected ==> get(s.env, v) == drop_t_p(get(b.env, v))
}

/// The step results: a failure Kani reports of the real run is one of Kani's (or Kani's run is
/// undecided earlier); the real run may also fail on `T` alone (another instance reports it);
/// where Kani's run goes on, the real one goes on or fails on `T` alone.
pub open spec fn dout(bo: SOut, so: SOut) -> bool {
    &&& bo == SOut::Ub(true) ==> (so == SOut::Ub(true) || so is Unsup)
    &&& bo is Unsup ==> so is Unsup
    &&& so is Ok ==> (bo is Ok || bo == SOut::Ub(false))
    &&& so == SOut::Ub(true) ==> (bo == SOut::Ub(true) || bo == SOut::Ub(false))
    &&& !(so == SOut::Ub(false))
}

/// A harmless node takes every foreign access, and stays harmless.
pub proof fn lemma_harmless_foreign(n: WNode, wr: bool)
    requires sn_ok(n), crate::watched_stub::harmless(n),
    ensures kstep(n, K::F, wr) is Some, crate::watched_stub::harmless(kstep(n, K::F, wr)->Some_0),
        sn_ok(kstep(n, K::F, wr)->Some_0),
{
}

/// An access through `w`'s bit, the real run with `T` reached as `kt`, Kani's without `T`.
pub proof fn lemma_dt_apply(b: Cfg, s: Cfg, dw: bool, pv: ISet<nat>, w: bool, kt: K, wr: bool)
    requires dt_rel(b, s, dw, pv), dw ==> !w,
    ensures ({
        let bo = sapply(b.m, crate::watched_stub::bk(w), kt, wr);
        let so = sapply(s.m, crate::watched_stub::bk(w), K::F, wr);
        &&& bo == SOut2::Ub(true) ==> so == SOut2::Ub(true)
        &&& so is Ub ==> so == SOut2::Ub(true) && bo == SOut2::Ub(true)
        &&& so is Ok ==> (bo is Ok || bo == SOut2::Ub(false))
        &&& (bo is Ok && so is Ok) ==> (if dw { so->Ok_0.w is None && crate::watched_stub::harmless(
            bo->Ok_0.w->Some_0) } else { so->Ok_0.w == bo->Ok_0.w })
        &&& bo is Ok ==> (bo->Ok_0.t is Some && !bo->Ok_0.t->Some_0.protected && bo->Ok_0.tw == b.m.tw
            && bo->Ok_0.wt == b.m.wt && bo->Ok_0.w is Some == b.m.w is Some)
        &&& so is Ok ==> (so->Ok_0.t is None && so->Ok_0.tw == s.m.tw && so->Ok_0.wt == s.m.wt)
    }),
{
    if dw {
        lemma_harmless_foreign(b.m.w->Some_0, wr);
    }
}

/// The real run fills `W` at a retag whose source Kani does not know: `W` is dead from then on.
pub open spec fn dt_fills(b: Cfg, s: Cfg, st: Stmt, ch: Ch) -> bool {
    ||| (st matches Stmt::Retag { src, g, .. } && get(s.env, src) is Unknown && get(b.env, src) is Tag
        && !new_is_cell(g) && ch is W && b.m.w is None)
    ||| (st matches Stmt::Keep { src, node, .. } && get(s.env, src) is Unknown && get(b.env, src)
        is Tag && crate::watched_stub::decl_ok(node) && ch is W && b.m.w is None)
}

pub open spec fn dt_ok(b: Cfg, s: Cfg, dw: bool, pv: ISet<nat>, st: Stmt, ch: Ch) -> bool {
    let bo = sstep(b, st, ch);
    let so = sstep(s, st, crate::watched_stub::adj(b.m, ch));
    &&& dout(bo, so)
    &&& (bo is Ok && so is Ok) ==> dt_rel(bo->Ok_0, so->Ok_0, dw || dt_fills(b, s, st, ch), pv)
}

/// The pointers of a step that writes one variable, the monitor kept or changed as given.
pub proof fn lemma_dt_env(b: Cfg, s: Cfg, dw: bool, dw2: bool, pv: ISet<nat>, b2: Cfg, s2: Cfg,
    dst: nat)
    requires
        dt_rel(b, s, dw, pv),
        cinv(b2), cinv(s2),
        b2.m.t is Some && !b2.m.t->Some_0.protected,
        s2.m.t is None && !s2.m.tw && !s2.m.wt,
        (if dw2 { b2.m.w is Some && crate::watched_stub::harmless(b2.m.w->Some_0) && s2.m.w is None }
            else { s2.m.w == b2.m.w }),
        forall|v: nat| v != dst ==> #[trigger] get(b2.env, v) == get(b.env, v),
        forall|v: nat| v != dst ==> #[trigger] get(s2.env, v) == get(s.env, v),
        get(s2.env, dst) == drop_t_p(get(b2.env, dst)) || get(s2.env, dst) is Unknown,
        dw2 && get(s2.env, dst) is Tag ==> crate::watched_stub::no_w(get(b2.env, dst)),
        (pv.contains(dst) && crate::watched_stub::is_own_w(get(b2.env, dst)) && !dw2
            && b2.m.w->Some_0.protected) ==> get(s2.env, dst) == drop_t_p(get(b2.env, dst)),
        b2.m.w is Some && b.m.w is Some ==> b2.m.w->Some_0.protected ==> b.m.w->Some_0.protected,
        dw ==> dw2,
        (dw2 && !dw) ==> forall|v: nat| v != dst ==> !(#[trigger] get(b.env, v) matches SPtr::Tag { w,
            .. } && w),
        (dw2 && !dw) ==> forall|v: nat| v != dst ==> !crate::watched_stub::is_own_w(#[trigger] get(
            b.env, v)),
    ensures dt_rel(b2, s2, dw2, pv),
{
    assert forall|v: nat| #[trigger] get(s2.env, v) == drop_t_p(get(b2.env, v)) || get(s2.env, v)
        is Unknown by {
        if v != dst {
            assert(get(s.env, v) == drop_t_p(get(b.env, v)) || get(s.env, v) is Unknown);
        }
    }
    assert forall|v: nat| dw2 && (#[trigger] get(s2.env, v)) is Tag implies crate::watched_stub::no_w(
        get(b2.env, v)) by {
        if v != dst {
            if dw {
                assert(get(s.env, v) is Tag);
            }
        }
    }
    assert forall|v: nat| pv.contains(v) && crate::watched_stub::is_own_w(#[trigger] get(b2.env, v))
        && !dw2 && b2.m.w->Some_0.protected implies get(s2.env, v) == drop_t_p(get(b2.env, v)) by {
        if v != dst {
            assert(crate::watched_stub::is_own_w(get(b.env, v)));
            lemma_get_ok(b.m, b.env, v);
        }
    }
}

pub proof fn lemma_dt_acc(b: Cfg, s: Cfg, dw: bool, pv: ISet<nat>, v: nat, wr: bool, dealloc: bool,
    ch: Ch)
    requires dt_rel(b, s, dw, pv),
    ensures dt_ok(b, s, dw, pv, if dealloc { Stmt::Dealloc { v } } else { Stmt::Acc { v, wr } }, ch),
{
    let st = if dealloc { Stmt::Dealloc { v } } else { Stmt::Acc { v, wr } };
    let wr2 = if dealloc { true } else { wr };
    let bp = get(b.env, v);
    let sp = get(s.env, v);
    assert(sp == drop_t_p(bp) || sp is Unknown);
    lemma_get_ok(b.m, b.env, v);
    if let SPtr::Tag { w, t, own } = sp {
        if dw {
            assert(sp is Tag);
            assert(crate::watched_stub::no_w(bp));
        }
        let kt = crate::watched_stub::bk(bp->Tag_t);
        lemma_dt_apply(b, s, dw, pv, w, kt, wr2);
        if let SOut::Ok(b2) = sstep(b, st, ch) {
            if let SOut::Ok(s2) = sstep(s, st, crate::watched_stub::adj(b.m, ch)) {
                lemma_step_inv(b, st, ch);
                lemma_step_inv(s, st, crate::watched_stub::adj(b.m, ch));
                assert(b2.env == b.env && s2.env == s.env);
                lemma_dt_env(b, s, dw, dw, pv, b2, s2, v);
            }
        }
    }
}

pub proof fn lemma_dt_end(b: Cfg, s: Cfg, dw: bool, pv: ISet<nat>, v: nat, ch: Ch)
    requires dt_rel(b, s, dw, pv), pv.contains(v),
    ensures dt_ok(b, s, dw, pv, Stmt::End { v }, ch),
{
    let st = Stmt::End { v };
    let bp = get(b.env, v);
    let sp = get(s.env, v);
    lemma_get_ok(b.m, b.env, v);
    lemma_get_ok(s.m, s.env, v);
    if crate::watched_stub::is_own_w(bp) && !dw && !b.m.w->Some_0.protected {
        assert(!crate::watched_stub::s_end(b.m.w->Some_0));
        assert(crate::w_unprotect(b.m.w->Some_0) == b.m.w->Some_0);
    } else if crate::watched_stub::is_own_w(bp) && !dw {
        assert(sp == drop_t_p(bp));
        if crate::watched_stub::s_end(b.m.w->Some_0) {
            lemma_dt_apply(b, s, dw, pv, true, crate::watched_stub::kt_of_w_end(b.m),
                crate::watched_stub::s_end_write(b.m.w->Some_0));
        }
    } else if crate::watched_stub::is_own_w(bp) && dw {
        assert(!crate::watched_stub::s_end(b.m.w->Some_0));
        if sp is Tag {
            assert(crate::watched_stub::no_w(bp));
        }
    } else if crate::watched_stub::is_own_t(bp) {
        assert(!crate::watched_stub::s_end(b.m.t->Some_0));
    }
    if let SOut::Ok(b2) = sstep(b, st, ch) {
        if let SOut::Ok(s2) = sstep(s, st, crate::watched_stub::adj(b.m, ch)) {
            lemma_step_inv(b, st, ch);
            lemma_step_inv(s, st, crate::watched_stub::adj(b.m, ch));
            assert(b2.env == b.env && s2.env == s.env);
            lemma_dt_env(b, s, dw, dw, pv, b2, s2, v);
        }
    }
}

pub proof fn lemma_drop_plain(p: SPtr)
    ensures drop_t_p(crate::watched_stub::plain(p)) == crate::watched_stub::plain(drop_t_p(p)),
        crate::watched_stub::no_w(p) ==> crate::watched_stub::no_w(crate::watched_stub::plain(p)),
        !crate::watched_stub::is_own_w(crate::watched_stub::plain(p)),
{
}

#[verifier::spinoff_prover]
pub proof fn lemma_dt_retag(b: Cfg, s: Cfg, dw: bool, pv: ISet<nat>, dst: nat, src: nat, g: Retag,
    ch: Ch)
    requires dt_rel(b, s, dw, pv),
    ensures dt_ok(b, s, dw, pv, Stmt::Retag { dst, src, g }, ch),
{
    let st = Stmt::Retag { dst, src, g };
    let ch2 = crate::watched_stub::adj(b.m, ch);
    let reads = g.covers && !new_is_cell(g);
    let bp = get(b.env, src);
    let sp = get(s.env, src);
    assert(sp == drop_t_p(bp) || sp is Unknown);
    lemma_get_ok(b.m, b.env, src);
    lemma_get_ok(s.m, s.env, src);
    assert(!new_wnode(g).initialized || reads);
    if let SOut::Ok(b2) = sstep(b, st, ch) {
        if let SOut::Ok(s2) = sstep(s, st, ch2) {
            lemma_step_inv(b, st, ch);
            lemma_step_inv(s, st, ch2);
            let dw2 = dw || dt_fills(b, s, st, ch);
            if let SPtr::Tag { w, t, own } = sp {
                if dw {
                    assert(crate::watched_stub::no_w(bp));
                }
                if reads {
                    lemma_dt_apply(b, s, dw, pv, w, crate::watched_stub::bk(bp->Tag_t), false);
                }
                assert(!dt_fills(b, s, st, ch));
                lemma_dt_env(b, s, dw, dw2, pv, b2, s2, dst);
            } else {
                if let SPtr::Tag { w, t, own } = bp {
                    assert(!reads);
                    if dt_fills(b, s, st, ch) {
                        assert(!dw);
                        assert forall|v: nat| v != dst implies !(#[trigger] get(b.env, v) matches
                            SPtr::Tag { w, .. } && w) by {
                            lemma_get_ok(b.m, b.env, v);
                        }
                        assert forall|v: nat| v != dst implies !crate::watched_stub::is_own_w(
                            #[trigger] get(b.env, v)) by {
                            lemma_get_ok(b.m, b.env, v);
                        }
                    }
                }
                lemma_dt_env(b, s, dw, dw2, pv, b2, s2, dst);
            }
        }
    }
    if sp is Unknown && bp is Tag && reads {
        assert(sstep(s, st, ch2) is Unsup);
    }
}

pub proof fn lemma_dt_simple(b: Cfg, s: Cfg, dw: bool, pv: ISet<nat>, st: Stmt, ch: Ch)
    requires
        dt_rel(b, s, dw, pv),
        stmt_ok(st, pv),
        st is Copy || st is Pass || st is Forget || st is Root || st is Wild || st is Expose
            || st is Indirect || st is Check,
    ensures dt_ok(b, s, dw, pv, st, ch),
{
    let ch2 = crate::watched_stub::adj(b.m, ch);
    if let SOut::Ok(b2) = sstep(b, st, ch) {
        if let SOut::Ok(s2) = sstep(s, st, ch2) {
            lemma_step_inv(b, st, ch);
            lemma_step_inv(s, st, ch2);
            match st {
                Stmt::Copy { dst, src } => {
                    assert(get(s.env, src) == drop_t_p(get(b.env, src)) || get(s.env, src) is Unknown);
                    if dw && get(s.env, src) is Tag {
                        assert(crate::watched_stub::no_w(get(b.env, src)));
                    }
                    lemma_dt_env(b, s, dw, dw, pv, b2, s2, dst);
                },
                Stmt::Pass { dst, src } => {
                    assert(get(s.env, src) == drop_t_p(get(b.env, src)) || get(s.env, src) is Unknown);
                    lemma_drop_plain(get(b.env, src));
                    if dw && get(s.env, src) is Tag {
                        assert(crate::watched_stub::no_w(get(b.env, src)));
                    }
                    lemma_dt_env(b, s, dw, dw, pv, b2, s2, dst);
                },
                Stmt::Forget { dst } | Stmt::Root { dst } => {
                    lemma_dt_env(b, s, dw, dw, pv, b2, s2, dst);
                },
                Stmt::Check { v, .. } => {
                    assert(b2 == b && s2 == s);
                },
                _ => {
                    assert(b2 == b && s2 == s);
                },
            }
        }
    }
    if let Stmt::Check { v, on } = st {
        assert(get(s.env, v) == drop_t_p(get(b.env, v)) || get(s.env, v) is Unknown);
    }
}

/// A keep: no access, fills a free `W` only, with an unprotected node.
#[verifier::spinoff_prover]
pub proof fn lemma_dt_keep(b: Cfg, s: Cfg, dw: bool, pv: ISet<nat>, dst: nat, src: nat, node: WNode,
    ch: Ch)
    requires dt_rel(b, s, dw, pv),
    ensures dt_ok(b, s, dw, pv, Stmt::Keep { dst, src, node }, ch),
{
    let st = Stmt::Keep { dst, src, node };
    let ch2 = crate::watched_stub::adj(b.m, ch);
    let bp = get(b.env, src);
    let sp = get(s.env, src);
    assert(sp == drop_t_p(bp) || sp is Unknown);
    lemma_get_ok(b.m, b.env, src);
    lemma_get_ok(s.m, s.env, src);
    if crate::watched_stub::decl_ok(node) {
        let b2 = sstep(b, st, ch)->Ok_0;
        let s2 = sstep(s, st, ch2)->Ok_0;
        lemma_step_inv(b, st, ch);
        lemma_step_inv(s, st, ch2);
        let dw2 = dw || dt_fills(b, s, st, ch);
        if let SPtr::Tag { w, t, own } = sp {
            if dw {
                assert(crate::watched_stub::no_w(bp));
            }
            assert(!dt_fills(b, s, st, ch));
            lemma_dt_env(b, s, dw, dw2, pv, b2, s2, dst);
        } else {
            if bp is Tag && ch is W && b.m.w is None {
                assert(!dw);
                assert forall|v: nat| v != dst implies !(#[trigger] get(b.env, v) matches SPtr::Tag { w,
                    .. } && w) by {
                    lemma_get_ok(b.m, b.env, v);
                }
                assert forall|v: nat| v != dst implies !crate::watched_stub::is_own_w(#[trigger] get(
                    b.env, v)) by {
                    lemma_get_ok(b.m, b.env, v);
                }
            }
            lemma_dt_env(b, s, dw, dw2, pv, b2, s2, dst);
        }
    }
}

pub proof fn lemma_dt_step(b: Cfg, s: Cfg, dw: bool, pv: ISet<nat>, st: Stmt, ch: Ch)
    requires dt_rel(b, s, dw, pv), stmt_ok(st, pv),
    ensures dt_ok(b, s, dw, pv, st, ch),
{
    match st {
        Stmt::Acc { v, wr } => lemma_dt_acc(b, s, dw, pv, v, wr, false, ch),
        Stmt::Dealloc { v } => lemma_dt_acc(b, s, dw, pv, v, true, true, ch),
        Stmt::Retag { dst, src, g } => lemma_dt_retag(b, s, dw, pv, dst, src, g, ch),
        Stmt::End { v } => lemma_dt_end(b, s, dw, pv, v, ch),
        Stmt::Keep { dst, src, node } => lemma_dt_keep(b, s, dw, pv, dst, src, node, ch),
        _ => lemma_dt_simple(b, s, dw, pv, st, ch),
    }
}

/// Without `T`, and choosing no slot, a run never fails on `T` alone.
pub proof fn lemma_no_t_run(c: Cfg, ss: Seq<Stmt>)
    requires cinv(c), c.m.t is None,
    ensures !(run(c, ss, nos(ss.len())) == SOut::Ub(false)),
    decreases ss.len(),
{
    if ss.len() > 0 {
        let st = ss[0];
        assert(nos(ss.len())[0] == Ch::No);
        assert(nos(ss.len()).drop_first() =~= nos(ss.drop_first().len()));
        match st {
            Stmt::End { v } => {
                lemma_get_ok(c.m, c.env, v);
            },
            _ => {},
        }
        if let SOut::Ok(c2) = sstep(c, st, Ch::No) {
            lemma_step_inv(c, st, Ch::No);
            lemma_no_t_run(c2, ss.drop_first());
        }
    }
}

pub open spec fn dt_fin(b: Cfg, s: Cfg, dw: bool, pv: ISet<nat>, ss: Seq<Stmt>, chs: Seq<Ch>,
    chs2: Seq<Ch>) -> bool {
    &&& chs2.len() == ss.len()
    &&& dout(run(b, ss, chs), run(s, ss, chs2))
    &&& (run(b, ss, chs) is Ok && run(s, ss, chs2) is Ok) ==> exists|dw2: bool| #[trigger] dt_rel(run(b,
        ss, chs)->Ok_0, run(s, ss, chs2)->Ok_0, dw2, pv) && (dw2 ==> (dw || b.m.w is None))
}

pub proof fn lemma_dt_run(b: Cfg, s: Cfg, dw: bool, pv: ISet<nat>, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires dt_rel(b, s, dw, pv), stmts_ok(ss, pv), chs.len() == ss.len(),
    ensures exists|chs2: Seq<Ch>| #[trigger] dt_fin(b, s, dw, pv, ss, chs, chs2),
    decreases ss.len(),
{
    if ss.len() == 0 {
        assert(dt_rel(run(b, ss, chs)->Ok_0, run(s, ss, chs)->Ok_0, dw, pv));
        assert(dt_fin(b, s, dw, pv, ss, chs, chs));
    } else {
        let st = ss[0];
        let ch = chs[0];
        let ch2 = crate::watched_stub::adj(b.m, ch);
        assert(stmt_ok(ss[0], pv));
        lemma_dt_step(b, s, dw, pv, st, ch);
        let bo = sstep(b, st, ch);
        let so = sstep(s, st, ch2);
        let rest = ss.drop_first();
        assert(stmts_ok(rest, pv)) by {
            assert forall|i: int| 0 <= i < rest.len() implies stmt_ok(#[trigger] rest[i], pv) by {
                assert(rest[i] == ss[i + 1]);
            }
        }
        if bo is Ok && so is Ok {
            let b2 = bo->Ok_0;
            let s2 = so->Ok_0;
            let dw2 = dw || dt_fills(b, s, st, ch);
            crate::watched_stub::lemma_step_slots(b, st, ch);
            lemma_dt_run(b2, s2, dw2, pv, rest, chs.drop_first());
            let r = choose|r: Seq<Ch>| #[trigger] dt_fin(b2, s2, dw2, pv, rest, chs.drop_first(), r);
            let chs2 = seq![ch2] + r;
            assert(chs2[0] == ch2);
            assert(chs2.drop_first() == r);
            assert(run(s, ss, chs2) == run(s2, rest, r));
            assert(run(b, ss, chs) == run(b2, rest, chs.drop_first()));
            if run(b, ss, chs) is Ok && run(s, ss, chs2) is Ok {
                let dw3 = choose|dw3: bool| #[trigger] dt_rel(run(b2, rest, chs.drop_first())->Ok_0, run(
                    s2, rest, r)->Ok_0, dw3, pv) && (dw3 ==> (dw2 || b2.m.w is None));
                assert(dw3 ==> (dw || b.m.w is None));
            }
            assert(dt_fin(b, s, dw, pv, ss, chs, chs2));
        } else if bo == SOut::Ub(false) && so is Ok {
            // The real run fails on `T` alone; Kani's goes on choosing no slot, and never fails on
            // a `T` it does not have.
            let s2 = so->Ok_0;
            lemma_step_inv(s, st, ch2);
            lemma_no_t_run(s2, rest);
            let chs2 = seq![ch2] + nos(rest.len());
            assert(chs2[0] == ch2);
            assert(chs2.drop_first() == nos(rest.len()));
            assert(run(s, ss, chs2) == run(s2, rest, nos(rest.len())));
            assert(dt_fin(b, s, dw, pv, ss, chs, chs2));
        } else {
            let chs2 = seq![ch2] + chs.drop_first();
            assert(chs2[0] == ch2);
            assert(dt_fin(b, s, dw, pv, ss, chs, chs2));
        }
    }
}

/// The latch's conditions on a state: the roots relation of the slots filled at entry, and each
/// carried pointer a tag the checks know (the `known` clause).
pub open spec fn latch_ok(ce: Cfg, x: Cfg, rr: spec_fn(WNode, WNode) -> bool, cr: ISet<nat>) -> bool {
    &&& ce.m.w is Some ==> (x.m.w is Some && rr(ce.m.w->Some_0, x.m.w->Some_0))
    &&& ce.m.t is Some ==> (x.m.t is Some && rr(ce.m.t->Some_0, x.m.t->Some_0))
    &&& forall|v: nat| cr.contains(v) ==> (#[trigger] get(x.env, v)) is Tag
}

/// **The link, where an iteration filled `T`.** At a loop head where `T` was free at entry and an
/// earlier iteration filled it (unprotected: its protector closed in its iteration), Kani runs the
/// next iteration from the head's view of the real state (`head_view`, `T` and its bits dropped).
/// If none of Kani's runs of the iteration fails as Kani reports, and each that reaches the latch
/// meets its conditions, the real iteration meets them where it reaches the latch. With
/// `theorem_loop_head_complete`, by induction on iterations, every real head state is a choice of the head.
pub proof fn theorem_loop_head_link(ce: Cfg, c: Cfg, lb: Seq<Stmt>, chs: Seq<Ch>, rr: spec_fn(WNode, WNode)
    -> bool, cr: ISet<nat>, pv: ISet<nat>)
    requires
        cinv(ce),
        cinv(c),
        cinv(head_view(ce, c, cr)),
        ce.m.t is None,
        c.m.t is Some && !c.m.t->Some_0.protected,
        ce.m.w is Some ==> c.m.w is Some,
        // A protected `W`'s own reference at the head is in a variable the loop kept, or carried.
        forall|v: nat| pv.contains(v) && crate::watched_stub::is_own_w(#[trigger] get(c.env, v))
            && c.m.w->Some_0.protected ==> (get(c.env, v) == get(ce.env, v) || cr.contains(v)),
        stmts_ok(lb, pv),
        chs.len() == lb.len(),
        run(c, lb, chs) is Ok,
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() ==> !kani_fails(#[trigger] run(head_view(ce, c, cr),
            lb, chs2)),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() && (#[trigger] run(head_view(ce, c, cr), lb, chs2))
            is Ok ==> latch_ok(ce, run(head_view(ce, c, cr), lb, chs2)->Ok_0, rr, cr),
    ensures latch_ok(ce, run(c, lb, chs)->Ok_0, rr, cr),
{
    let h = head_view(ce, c, cr);
    assert forall|v: nat| #[trigger] get(h.env, v) == drop_t_p(get(c.env, v)) || get(h.env, v)
        is Unknown by {
        lemma_get_ok(ce.m, ce.env, v);
    }
    assert forall|v: nat| pv.contains(v) && crate::watched_stub::is_own_w(#[trigger] get(c.env, v))
        && !false && c.m.w->Some_0.protected implies get(h.env, v) == drop_t_p(get(c.env, v)) by {
        lemma_get_ok(ce.m, ce.env, v);
        lemma_get_ok(c.m, c.env, v);
    }
    assert(dt_rel(c, h, false, pv));
    lemma_dt_run(c, h, false, pv, lb, chs);
    let chs2 = choose|r: Seq<Ch>| #[trigger] dt_fin(c, h, false, pv, lb, chs, r);
    assert(!kani_fails(run(h, lb, chs2)));
    assert(run(h, lb, chs2) is Ok);
    let c2 = run(c, lb, chs)->Ok_0;
    let h2 = run(h, lb, chs2)->Ok_0;
    let dw2 = choose|dw2: bool| #[trigger] dt_rel(c2, h2, dw2, pv) && (dw2 ==> (false || c.m.w is None));
    assert(latch_ok(ce, h2, rr, cr));
    if ce.m.w is Some {
        assert(!dw2);
        assert(h2.m.w == c2.m.w);
    }
    assert forall|v: nat| cr.contains(v) implies (#[trigger] get(c2.env, v)) is Tag by {
        assert(get(h2.env, v) is Tag);
        assert(get(h2.env, v) == drop_t_p(get(c2.env, v)) || get(h2.env, v) is Unknown);
    }
}

// ---------------------------------------------------------------------------------------------
// The link to the latch checks where `T` is kept (filled at entry, or free at the head): the exact
// simulation, after erasing the stale own references of an unprotected `W` that the head forgets
// ---------------------------------------------------------------------------------------------

/// `a2` is `a` with some own references of an unprotected `W` made plain (no other change).
pub open spec fn er_rel(a: Cfg, a2: Cfg) -> bool {
    &&& a.m == a2.m
    &&& forall|v: nat| #[trigger] get(a2.env, v) == get(a.env, v) || (crate::watched_stub::is_own_w(
        get(a.env, v)) && !a.m.w->Some_0.protected && get(a2.env, v) == crate::watched_stub::plain(
        get(a.env, v)))
}

pub open spec fn er_ok(a: Cfg, a2: Cfg, st: Stmt, ch: Ch) -> bool {
    &&& sstep(a, st, ch) is Ok == sstep(a2, st, ch) is Ok
    &&& !(sstep(a, st, ch) is Ok) ==> sstep(a, st, ch) == sstep(a2, st, ch)
    &&& sstep(a, st, ch) is Ok ==> er_rel(sstep(a, st, ch)->Ok_0, sstep(a2, st, ch)->Ok_0)
}

/// A step that writes `dst` with the same value in both, or with an own reference made plain.
pub proof fn lemma_er_write(a: Cfg, a2: Cfg, b: Cfg, b2: Cfg, dst: nat)
    requires
        er_rel(a, a2),
        cinv(a),
        b.m == b2.m,
        a.m.w is Some ==> (b.m.w is Some && b.m.w->Some_0.protected == a.m.w->Some_0.protected),
        forall|v: nat| v != dst ==> #[trigger] get(b.env, v) == get(a.env, v),
        forall|v: nat| v != dst ==> #[trigger] get(b2.env, v) == get(a2.env, v),
        get(b2.env, dst) == get(b.env, dst) || (crate::watched_stub::is_own_w(get(b.env, dst))
            && !b.m.w->Some_0.protected && get(b2.env, dst) == crate::watched_stub::plain(get(b.env,
            dst))),
    ensures er_rel(b, b2),
{
    assert forall|v: nat| #[trigger] get(b2.env, v) == get(b.env, v) || (crate::watched_stub::is_own_w(
        get(b.env, v)) && !b.m.w->Some_0.protected && get(b2.env, v) == crate::watched_stub::plain(get(
        b.env, v))) by {
        if v != dst {
            assert(get(b2.env, v) == get(a2.env, v));
            assert(get(b.env, v) == get(a.env, v));
            lemma_get_ok(a.m, a.env, v);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_er_retag(a: Cfg, a2: Cfg, dst: nat, src: nat, g: Retag, ch: Ch)
    requires er_rel(a, a2), cinv(a),
    ensures er_ok(a, a2, Stmt::Retag { dst, src, g }, ch),
{
    let st = Stmt::Retag { dst, src, g };
    lemma_get_ok(a.m, a.env, src);
    if let SOut::Ok(b) = sstep(a, st, ch) {
        let b2 = sstep(a2, st, ch)->Ok_0;
        if let SPtr::Tag { w, t, own } = get(a.env, src) {
            if g.covers && !new_is_cell(g) {
                crate::watched_stub::lemma_proj_acc(a.m, w, t, false);
            }
        }
        lemma_er_write(a, a2, b, b2, dst);
    }
}

pub proof fn lemma_er_step(a: Cfg, a2: Cfg, st: Stmt, ch: Ch)
    requires er_rel(a, a2), cinv(a),
    ensures er_ok(a, a2, st, ch),
{
    match st {
        Stmt::Acc { v, .. } | Stmt::Dealloc { v } | Stmt::Check { v, .. } => {
            lemma_get_ok(a.m, a.env, v);
        },
        Stmt::End { v } => {
            lemma_get_ok(a.m, a.env, v);
            if get(a2.env, v) != get(a.env, v) {
                assert(!crate::watched_stub::s_end(a.m.w->Some_0));
                assert(crate::w_unprotect(a.m.w->Some_0) == a.m.w->Some_0);
            }
        },
        Stmt::Retag { dst, src, g } => lemma_er_retag(a, a2, dst, src, g, ch),
        Stmt::Keep { dst, src, node } => {
            lemma_get_ok(a.m, a.env, src);
            if let SOut::Ok(b) = sstep(a, st, ch) {
                let b2 = sstep(a2, st, ch)->Ok_0;
                lemma_er_write(a, a2, b, b2, dst);
            }
        },
        Stmt::Copy { dst, src } | Stmt::Pass { dst, src } => {
            lemma_get_ok(a.m, a.env, src);
            let b = sstep(a, st, ch)->Ok_0;
            let b2 = sstep(a2, st, ch)->Ok_0;
            lemma_er_write(a, a2, b, b2, dst);
        },
        Stmt::Forget { dst } | Stmt::Root { dst } => {
            let b = sstep(a, st, ch)->Ok_0;
            let b2 = sstep(a2, st, ch)->Ok_0;
            lemma_er_write(a, a2, b, b2, dst);
        },
        _ => {},
    }
}

pub proof fn lemma_er_run(a: Cfg, a2: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires er_rel(a, a2), cinv(a),
    ensures
        run(a, ss, chs) is Ok == run(a2, ss, chs) is Ok,
        !(run(a, ss, chs) is Ok) ==> run(a, ss, chs) == run(a2, ss, chs),
        run(a, ss, chs) is Ok ==> er_rel(run(a, ss, chs)->Ok_0, run(a2, ss, chs)->Ok_0),
    decreases ss.len(),
{
    if ss.len() > 0 {
        lemma_er_step(a, a2, ss[0], chs[0]);
        if let SOut::Ok(b) = sstep(a, ss[0], chs[0]) {
            lemma_step_inv(a, ss[0], chs[0]);
            lemma_er_run(b, sstep(a2, ss[0], chs[0])->Ok_0, ss.drop_first(), chs.drop_first());
        }
    }
}

/// The real head state with the own references the head forgets made plain: those of an
/// unprotected `W` in variables the loop changed and does not carry (stale tag locals).
pub open spec fn er_cfg(ce: Cfg, c: Cfg, cr: ISet<nat>) -> Cfg {
    mk(c.m, Map::new(c.env.dom(), |v: nat| if !cr.contains(v) && get(c.env, v) != get(ce.env, v)
        && crate::watched_stub::is_own_w(c.env[v]) && !c.m.w->Some_0.protected {
        crate::watched_stub::plain(c.env[v])
    } else {
        c.env[v]
    }))
}

/// **The link where `T` is kept** (filled at entry, or free at the head). The head keeps `T` and
/// forgets the pointers the loop changed and does not carry. A protector variable holding a
/// protected `W`'s own reference, or `T`'s, is one the head keeps (only the retag that fills a slot
/// makes its own reference, and a slot filled before the loop is never refilled in it). If none of
/// Kani's runs of the iteration from the head's view fails as Kani reports, and each that reaches
/// the latch meets its checks, the real iteration meets them where it reaches the latch.
pub proof fn theorem_loop_head_link_kept(ce: Cfg, c: Cfg, lb: Seq<Stmt>, chs: Seq<Ch>, rr: spec_fn(WNode,
    WNode) -> bool, cr: ISet<nat>, pv: ISet<nat>)
    requires
        cinv(ce),
        cinv(c),
        cinv(head_view(ce, c, cr)),
        ce.m.t is Some || c.m.t is None,
        ce.m.w is Some ==> c.m.w is Some,
        ce.m.t is Some ==> c.m.t is Some,
        forall|v: nat| pv.contains(v) && ((crate::watched_stub::is_own_w(#[trigger] get(c.env, v))
            && c.m.w->Some_0.protected) || crate::watched_stub::is_own_t(get(c.env, v))) ==> (get(
            c.env, v) == get(ce.env, v) || cr.contains(v)),
        stmts_ok(lb, pv),
        chs.len() == lb.len(),
        run(c, lb, chs) is Ok,
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() ==> !kani_fails(#[trigger] run(head_view(ce, c, cr),
            lb, chs2)),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() && (#[trigger] run(head_view(ce, c, cr), lb, chs2))
            is Ok ==> latch_ok(ce, run(head_view(ce, c, cr), lb, chs2)->Ok_0, rr, cr),
    ensures latch_ok(ce, run(c, lb, chs)->Ok_0, rr, cr),
{
    let h = head_view(ce, c, cr);
    let cs = er_cfg(ce, c, cr);
    assert forall|v: nat| #[trigger] get(cs.env, v) == get(c.env, v) || (crate::watched_stub::is_own_w(
        get(c.env, v)) && !c.m.w->Some_0.protected && get(cs.env, v) == crate::watched_stub::plain(get(
        c.env, v))) by {}
    assert(er_rel(c, cs));
    assert forall|v: nat| cs.env.dom().contains(v) implies crate::watched_stub::ptr_ok(cs.m,
        #[trigger] cs.env[v]) by {
        assert(crate::watched_stub::ptr_ok(c.m, c.env[v]));
    }
    assert(cinv(cs));
    assert(h.m == c.m);
    assert forall|v: nat| crate::watched_stub::var_rel(#[trigger] get(cs.env, v), get(h.env, v), false,
        false, pv.contains(v)) by {
        lemma_get_ok(c.m, c.env, v);
        lemma_get_ok(ce.m, ce.env, v);
    }
    if c.m.w is Some {
        crate::watched_stub::lemma_dom_refl(c.m.w->Some_0);
    }
    if c.m.t is Some {
        crate::watched_stub::lemma_dom_refl(c.m.t->Some_0);
    }
    assert(rel(cs, h, false, false, pv));
    assert(crate::watched_stub_after_call::exact(cs, h, false, false));
    lemma_er_run(c, cs, lb, chs);
    crate::watched_stub_after_call::lemma_xrun_fin(cs, h, false, false, pv, lb, chs);
    let chs2 = choose|r: Seq<Ch>| #[trigger] crate::watched_stub_after_call::xfin(cs, h, false, false, pv, lb, chs,
        r);
    assert(!kani_fails(run(h, lb, chs2)));
    assert(run(h, lb, chs2) is Ok);
    let c2 = run(c, lb, chs)->Ok_0;
    let cs2 = run(cs, lb, chs)->Ok_0;
    let h2 = run(h, lb, chs2)->Ok_0;
    let (dw2, dt2) = choose|dw2: bool, dt2: bool| #[trigger] rel(cs2, h2, dw2, dt2, pv)
        && crate::watched_stub_after_call::exact(cs2, h2, dw2, dt2) && (dw2 ==> (false || cs.m.w is None)) && (
        dt2 ==> (false || cs.m.t is None)) && (false ==> dw2) && (false ==> dt2);
    assert(latch_ok(ce, h2, rr, cr));
    assert forall|v: nat| cr.contains(v) implies (#[trigger] get(c2.env, v)) is Tag by {
        assert(get(h2.env, v) is Tag);
        crate::watched_stub::lemma_var_rel(cs2.env, h2.env, dw2, dt2, pv, v);
    }
}

} // verus!
