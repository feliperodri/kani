// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The stub theorem for the mask code (`kani_aliasing_watched_monitor_m!`, the monitor Kani
//! runs by default): the model's events are the code's. Every event
//! of the mask code computes the `k`-slot monitor's event on the view `mview`
//! (`watched_impl_m.rs`), whatever hint the compiler gives the site, so the mask code's runs of
//! a program are the `k`-slot monitor's (`watched_stub_kcode.rs`), and the stub theorem holds
//! for them. Needs the mask code's annotations: `--cfg watched_annot`.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::{Retag, new_is_cell};
use crate::watched_impl_m::{WatchedState, MNbPlan, mview, minv, minit, maccess_fn, mdealloc_fn,
    mend_fn, mnb_plan, mnb_tag, mnb_rel, mexpose_fn, lemma_maccess, lemma_mdealloc, lemma_mend,
    lemma_mnb, lemma_mhint, lemma_mhint_wrong, lemma_mhint_nb, lemma_minit, lemma_mexpose};
use crate::watched_impl::{WATCHED_OK, WATCHED_UNKNOWN, WATCHED_UNKNOWN_TAG, WATCHED_EXPOSED_TAG};
use crate::watched_kspec::*;
use crate::watched_kcompose::*;
use crate::watched_stub::{SPtr, SOut, Cfg, Stmt, Ch, get, sstep, run, failed, kani_fails, Call,
    seg_e, seg_a, seg_f, seg_p, call_body, call_stub, call_wf, proof_ok, prot_closed, stmts_ok,
    init_cfg, args_known};
use crate::watched_stub_kcode::{KCfg, KOut, ktag, kstep_st, krun, kvar, kvar_at, kcorr, kst_ok,
    kst_oks, noexp, kstep_rel, lemma_proof_no_expose, krun_stub, lemma_kstep_corr, lemma_k_unknown_access, mchs, kchs, lemma_mchs_kchs,
    kcfg0, lemma_kinit_corr, kargs_known, lemma_kvar_ptr, lemma_kst_oks_add, lemma_kst_oks_stub,
    lemma_run_noretag, lemma_kcode_core, lemma_kst_oks_progs, kcfgs, lemma_kcfgs};

verus! {

// =============================================================================================
// The mask code's runs
// =============================================================================================

/// The mask code's configuration: its state and the tag local of each pointer variable.
pub struct MCfg {
    pub s: WatchedState,
    pub tags: Map<nat, u8>,
    /// A footprint stub has begun (`fp_expose_stop` then marks instead of stopping).
    pub stubbed: bool,
}

/// The run goes on, a check fails, or the run stops (`assume(false)` after an exposure).
pub enum MOut {
    Ok(MCfg),
    Fail,
    Stop,
}

pub open spec fn mtag(c: MCfg, v: nat) -> u8 {
    if c.tags.dom().contains(v) { c.tags[v] } else { WATCHED_UNKNOWN_TAG }
}

pub open spec fn mres(code: u8, c: MCfg, s2: WatchedState) -> MOut {
    if code == WATCHED_OK { MOut::Ok(MCfg { s: s2, ..c }) } else { MOut::Fail }
}

/// One step of the mask code for a statement, with the hint `mw` the compiler gives the site
/// (`watched_access_hint`, `watched_new_borrow_hint`, `watched_dealloc_hint`;
/// `watched_end_protector`; `watched_aliasing_expose`'s `watched_expose`, then `assume(false)`
/// unless a stub has begun, where `fp_expose_stop` sets `many_exposed`): `o` is a result the
/// code can give. The new state of `watched_new_borrow_hint` is one `mnb_rel` allows (its
/// `verus_spec`).
pub open spec fn mstep_st(c: MCfg, st: Stmt, ch: u8, mw: bool, o: MOut) -> bool {
    match st {
        Stmt::Acc { v, wr } => {
            let r = maccess_fn(c.s, mtag(c, v), wr, mw);
            o == mres(r.0, c, r.1)
        },
        Stmt::Retag { dst, src, g } => {
            let p = mtag(c, src);
            let rd = if g.covers && !new_is_cell(g) {
                maccess_fn(c.s, p, false, mw)
            } else {
                (WATCHED_OK, c.s)
            };
            if rd.0 != WATCHED_OK {
                o == MOut::Fail
            } else {
                let pl = mnb_plan(rd.1, p, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                    g.is_protected, ch, mw);
                let r = mnb_tag(rd.1, p, pl);
                &&& o is Ok
                &&& mnb_rel(rd.1, o->Ok_0.s, p, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                    g.is_protected, g.is_strong, ch, mw, r)
                &&& o->Ok_0.tags == c.tags.insert(dst, r)
                &&& o->Ok_0.stubbed == c.stubbed
            }
        },
        Stmt::End { v } => {
            let r = mend_fn(c.s, mtag(c, v));
            o == mres(r.0, c, r.1)
        },
        Stmt::Dealloc { v } => {
            let r = mdealloc_fn(c.s, mtag(c, v), mw);
            o == mres(r.0, c, r.1)
        },
        Stmt::Copy { dst, src } => o == MOut::Ok(MCfg { tags: c.tags.insert(dst, mtag(c, src)), ..c }),
        Stmt::Pass { dst, src } => o == MOut::Ok(MCfg { tags: c.tags.insert(dst, mtag(c, src)), ..c }),
        Stmt::Forget { dst } => o == MOut::Ok(MCfg { tags: c.tags.insert(dst, WATCHED_UNKNOWN_TAG), ..c }),
        Stmt::Root { dst } => o == MOut::Ok(MCfg { tags: c.tags.insert(dst, 0u8), ..c }),
        Stmt::Expose { v } => {
            let r = mexpose_fn(c.s, mtag(c, v), true);
            if r.0 {
                o == MOut::Ok(MCfg { s: r.1, ..c })
            } else if c.stubbed {
                o == MOut::Ok(MCfg { s: WatchedState { many_exposed: true, ..c.s }, ..c })
            } else {
                o == MOut::Stop
            }
        },
        Stmt::Wild => {
            let r = maccess_fn(c.s, WATCHED_EXPOSED_TAG, false, mw);
            o == mres(r.0, c, r.1)
        },
        Stmt::Check { v, on } => o == (if on && mtag(c, v) > 0xE0u8 { MOut::Fail } else { MOut::Ok(c) }),
        Stmt::Keep { .. } => o == MOut::Fail,
        _ => o == MOut::Ok(c),
    }
}

/// A run of the mask code with the choices `chs` and the hints `mws`, and its result `o` (the
/// configuration at the end, or a failed check).
pub open spec fn mruns(c: MCfg, ss: Seq<Stmt>, chs: Seq<u8>, mws: Seq<bool>, o: MOut) -> bool
    decreases ss.len(),
{
    if ss.len() == 0 {
        o == MOut::Ok(c)
    } else {
        exists|o1: MOut|
            #[trigger] mstep_st(c, ss[0], chs[0], mws[0], o1) && match o1 {
                MOut::Ok(c2) => mruns(c2, ss.drop_first(), chs.drop_first(), mws.drop_first(), o),
                _ => o == o1,
            }
    }
}

/// The mask code's configuration and the `k`-slot code's: the view, and the same tags.
pub open spec fn mcorr(mc: MCfg, kc: KCfg) -> bool {
    &&& minv(mc.s)
    &&& mview(mc.s) == kc.s
    &&& mc.tags == kc.tags
    &&& mc.stubbed == kc.stubbed
}

// =============================================================================================
// One step
// =============================================================================================

/// An access of the mask code, with any hint, is the `k`-slot code's.
pub proof fn lemma_macc_hint(s: WatchedState, tag: u8, wr: bool, mw: bool)
    requires minv(s), tag != WATCHED_EXPOSED_TAG,
    ensures
        maccess_fn(s, tag, wr, mw).0 == kaccess(mview(s), tag, wr, true).0,
        mview(maccess_fn(s, tag, wr, mw).1) == kaccess(mview(s), tag, wr, true).1,
        minv(maccess_fn(s, tag, wr, mw).1),
        mdealloc_fn(s, tag, mw).0 == kdealloc(mview(s), tag, true).0,
        mview(mdealloc_fn(s, tag, mw).1) == kdealloc(mview(s), tag, true).1,
        minv(mdealloc_fn(s, tag, mw).1),
{
    lemma_mhint(s, tag, wr, mw, true, false, false, false, false, false, 0u8);
    lemma_maccess(s, tag, wr, true);
    lemma_mdealloc(s, tag, true);
}

/// A step of the mask code is the `k`-slot code's step on the view.
#[verifier::spinoff_prover]
pub proof fn lemma_mstep_lift(mc: MCfg, kc: KCfg, c: Cfg, pv: ISet<nat>, st: Stmt, ch: u8, mw: bool,
    o: MOut)
    requires mcorr(mc, kc), kcorr(kc, c, pv), mstep_st(mc, st, ch, mw, o),
    ensures
        (o is Fail) == (kstep_st(kc, st, ch) is Fail),
        (o is Stop) == (kstep_st(kc, st, ch) is Stop),
        o is Ok ==> mcorr(o->Ok_0, kstep_st(kc, st, ch)->Ok_0),
{
    hide(maccess_fn);
    hide(kaccess);
    hide(mdealloc_fn);
    hide(kdealloc);
    hide(mend_fn);
    hide(kend);
    hide(mnb_plan);
    hide(mnb_rel);
    hide(mnb_tag);
    hide(knb_state);
    hide(knb_tag);
    hide(mview);
    hide(ksinv);
    match st {
        Stmt::Acc { v, wr } => {
            assert(kvar_at(kc, c, pv, v));
            assert(mtag(mc, v) == ktag(kc, v));
            lemma_macc_hint(mc.s, ktag(kc, v), wr, mw);
        },
        Stmt::Dealloc { v } => {
            assert(kvar_at(kc, c, pv, v));
            assert(mtag(mc, v) == ktag(kc, v));
            lemma_macc_hint(mc.s, ktag(kc, v), true, mw);
        },
        Stmt::End { v } => {
            assert(mtag(mc, v) == ktag(kc, v));
            lemma_mend(mc.s, ktag(kc, v));
        },
        Stmt::Retag { dst, src, g } => {
            assert(kvar_at(kc, c, pv, src));
            let p = ktag(kc, src);
            assert(mtag(mc, src) == p);
            lemma_macc_hint(mc.s, p, false, mw);
            let reads = g.covers && !new_is_cell(g);
            let rd = if reads { maccess_fn(mc.s, p, false, mw) } else { (WATCHED_OK, mc.s) };
            let rk = if reads { kaccess(kc.s, p, false, true) } else { (WATCHED_OK, kc.s) };
            assert(rd.0 == rk.0 && mview(rd.1) == rk.1 && minv(rd.1));
            if rd.0 == WATCHED_OK {
                let pl = mnb_plan(rd.1, p, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                    g.is_protected, ch, mw);
                let r = mnb_tag(rd.1, p, pl);
                lemma_mhint(rd.1, p, false, mw, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                    g.is_protected, ch);
                lemma_mhint_nb(rd.1, o->Ok_0.s, p, mw, true, g.covers, g.in_cell, g.freeze,
                    g.is_shared, g.is_protected, g.is_strong, ch, r);
                lemma_mnb(rd.1, o->Ok_0.s, p, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                    g.is_protected, g.is_strong, ch, true, r);
                assert(kstep_st(kc, st, ch) == KOut::Ok(KCfg {
                    s: knb_state(rk.1, p, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                        g.is_protected, g.is_strong, ch, true),
                    tags: kc.tags.insert(dst, knb_tag(rk.1, p, true, g.covers, g.in_cell, g.freeze,
                        g.is_shared, g.is_protected, ch, true)),
                    stubbed: kc.stubbed,
                }));
            }
        },
        Stmt::Copy { dst, src } => {
            assert(mtag(mc, src) == ktag(kc, src));
        },
        Stmt::Pass { dst, src } => {
            assert(mtag(mc, src) == ktag(kc, src));
        },
        Stmt::Wild => {
            reveal(ksinv);
            lemma_k_unknown_access(kc.s, WATCHED_EXPOSED_TAG, false);
            if mw {
                lemma_maccess(mc.s, WATCHED_EXPOSED_TAG, false, true);
            } else {
                lemma_mhint_wrong(mc.s, false, true, false, false, false, false, false, 0u8);
            }
        },
        Stmt::Check { v, on } => {
            assert(mtag(mc, v) == ktag(kc, v));
        },
        Stmt::Expose { v } => {
            assert(mtag(mc, v) == ktag(kc, v));
            lemma_mexpose(mc.s, ktag(kc, v), true);
            let r = mexpose_fn(mc.s, ktag(kc, v), true);
            if !r.0 && mc.stubbed {
                let s2 = WatchedState { many_exposed: true, ..mc.s };
                assert(mview(s2) == KState { many_exposed: true, ..mview(mc.s) }) by {
                    reveal(mview);
                }
                assert(minv(s2));
            }
        },
        _ => {},
    }
}

// =============================================================================================
// Runs
// =============================================================================================

/// The mask code's run and the model's run with the code's choices, with any hints: a failed
/// check of the code is a failure of the model, a failure Kani reports in the model is a failed
/// check of the code, and where the model's run goes on, the code's does.
pub proof fn lemma_mruns_corr(mc: MCfg, kc: KCfg, c: Cfg, pv: ISet<nat>, ss: Seq<Stmt>,
    chs: Seq<u8>, mws: Seq<bool>, o: MOut)
    requires
        mcorr(mc, kc),
        kcorr(kc, c, pv),
        kst_oks(ss, pv),
        chs.len() == ss.len(),
        mws.len() == ss.len(),
        mruns(mc, ss, chs, mws, o),
    ensures
        o is Fail ==> failed(run(c, ss, mchs(chs))),
        (kc.stubbed || noexp(ss)) ==> (kani_fails(run(c, ss, mchs(chs))) ==> o is Fail),
        (kc.stubbed || noexp(ss)) ==> (run(c, ss, mchs(chs)) is Ok ==> (o is Ok && krun(kc, ss, chs)
            is Ok && mcorr(o->Ok_0, krun(kc, ss, chs)->Ok_0) && kcorr(krun(kc, ss, chs)->Ok_0, run(c,
            ss, mchs(chs))->Ok_0, pv))),
    decreases ss.len(),
{
    if ss.len() > 0 {
        let o1 = choose|o1: MOut|
            #[trigger] mstep_st(mc, ss[0], chs[0], mws[0], o1) && match o1 {
                MOut::Ok(c2) => mruns(c2, ss.drop_first(), chs.drop_first(), mws.drop_first(), o),
                _ => o == o1,
            };
        if noexp(ss) {
            assert(!(ss[0] is Expose));
            assert forall|i: int| 0 <= i < ss.drop_first().len() implies !(
                #[trigger] ss.drop_first()[i] is Expose) by {
                assert(!(ss[i + 1] is Expose));
            }
        }
        assert(kst_ok(ss[0], pv));
        lemma_mstep_lift(mc, kc, c, pv, ss[0], chs[0], mws[0], o1);
        lemma_kstep_corr(kc, c, pv, ss[0], chs[0]);
        let mcs = mchs(chs);
        assert(mcs[0] == mch_of(chs[0]));
        assert(mcs.drop_first() =~= mchs(chs.drop_first()));
        if let MOut::Ok(mc2) = o1 {
            let kc2 = kstep_st(kc, ss[0], chs[0])->Ok_0;
            if let SOut::Ok(c2) = sstep(c, ss[0], mch_of(chs[0])) {
                assert forall|i: int| 0 <= i < ss.drop_first().len() implies kst_ok(
                    #[trigger] ss.drop_first()[i], pv) by {
                    assert(kst_ok(ss[i + 1], pv));
                }
                lemma_mruns_corr(mc2, kc2, c2, pv, ss.drop_first(), chs.drop_first(),
                    mws.drop_first(), o);
            }
        }
    }
}

pub open spec fn mch_of(ch: u8) -> Ch {
    crate::watched_stub_kcode::mch(ch)
}


// =============================================================================================
// The theorem for the mask code
// =============================================================================================

/// The mask code's configuration at the start: `watched_initialize`'s state, no pointer yet, no
/// stub.
pub open spec fn mcfg0(s: WatchedState) -> MCfg {
    MCfg { s, tags: Map::empty(), stubbed: false }
}

/// The same, as if a stub had begun (`st0`): see `kcfgs`.
pub open spec fn mcfgs(s: WatchedState, st0: bool) -> MCfg {
    MCfg { s, tags: Map::empty(), stubbed: st0 }
}

/// The stub's gate check: every argument into the tracked object has a tag the checks know.
pub open spec fn margs_known(k: Call, mc: MCfg) -> bool {
    forall|i: int| 0 <= i < k.cv.len() ==> (#[trigger] k.entry[i] is Out || mtag(mc, k.cv[i])
        <= 0xE0u8)
}

/// Every run of the mask code on the program with the stub, with the choices `chs` and any
/// hints, fails a check: in the caller's prefix, at the stub's check of the arguments' tags,
/// or in the stub or the rest of the caller (where no exposure stops a run).
pub open spec fn mstub_fails(s0: WatchedState, st0: bool, k: Call, pre: Seq<Stmt>,
    cont: Seq<Stmt>, chs: Seq<u8>) -> bool {
    let n = pre.len() as int;
    forall|mws: Seq<bool>, o1: MOut|
        mws.len() == chs.len() && #[trigger] mruns(mcfgs(s0, st0), pre, chs.subrange(0, n),
            mws.subrange(0, n), o1) ==> match o1 {
            MOut::Fail => true,
            MOut::Stop => false,
            MOut::Ok(mc) => !margs_known(k, mc) || forall|o2: MOut| #[trigger]
                mruns(MCfg { stubbed: true, ..mc }, call_stub(k) + cont, chs.subrange(n, chs.len()
                    as int), mws.subrange(n, mws.len() as int), o2) ==> o2 is Fail,
        }
}

/// The mask code's start is the `k`-slot code's and the model's.
pub proof fn lemma_mstart(s0: WatchedState, obj: usize, off: usize, ne: u8, ev: ISet<nat>,
    st0: bool)
    requires minit(s0, obj, off, ne),
    ensures
        mcorr(mcfgs(s0, st0), kcfgs(mview(s0), st0)),
        kcorr(kcfgs(mview(s0), st0), init_cfg(), ev),
        kinit(mview(s0), obj, off, ne),
{
    lemma_minit(s0, obj, off, ne);
    lemma_kinit_corr(mview(s0), obj, off, ne, ev);
    lemma_kcfgs(mview(s0), st0);
}

/// The stub program fails in every mask run with the choices `chs2` when the model's run fails
/// as Kani reports it with the model's choices, or when the model's prefix ends with an argument
/// the checks do not know.
pub proof fn lemma_mstub_fails(s0: WatchedState, obj: usize, off: usize, ne: u8, k: Call,
    ev: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>, chs2: Seq<u8>, st0: bool)
    requires
        minit(s0, obj, off, ne),
        kst_oks(pre, ev),
        st0 || noexp(pre),
        kst_oks(call_stub(k) + cont, ev),
        chs2.len() == pre.len() + call_stub(k).len() + cont.len(),
        kani_fails(run(init_cfg(), pre + (call_stub(k) + cont), mchs(chs2))) || (run(init_cfg(),
            pre, mchs(chs2.subrange(0, pre.len() as int))) is Ok && !args_known(k, run(init_cfg(),
            pre, mchs(chs2.subrange(0, pre.len() as int)))->Ok_0)),
    ensures mstub_fails(s0, st0, k, pre, cont, chs2),
{
    let n = pre.len() as int;
    let rest = call_stub(k) + cont;
    let c0 = init_cfg();
    let kc0 = kcfgs(mview(s0), st0);
    lemma_mstart(s0, obj, off, ne, ev, st0);
    let chp = chs2.subrange(0, n);
    let chr = chs2.subrange(n, chs2.len() as int);
    assert(chs2 =~= chp + chr);
    assert(mchs(chs2) =~= mchs(chp) + mchs(chr));
    crate::watched_stub::lemma_run_append(c0, pre, rest, mchs(chp), mchs(chr));
    assert forall|mws: Seq<bool>, o1: MOut|
        mws.len() == chs2.len() && #[trigger] mruns(mcfgs(s0, st0), pre, chs2.subrange(0, n),
            mws.subrange(0, n), o1) implies match o1 {
            MOut::Fail => true,
            MOut::Stop => false,
            MOut::Ok(mc) => !margs_known(k, mc) || forall|o2: MOut| #[trigger]
                mruns(MCfg { stubbed: true, ..mc }, call_stub(k) + cont, chs2.subrange(n, chs2.len()
                    as int), mws.subrange(n, mws.len() as int), o2) ==> o2 is Fail,
        } by {
        lemma_mruns_corr(mcfgs(s0, st0), kc0, c0, ev, pre, chp, mws.subrange(0, n), o1);
        if let SOut::Ok(c1) = run(c0, pre, mchs(chp)) {
            let mc1 = o1->Ok_0;
            let kc1 = krun(kc0, pre, chp)->Ok_0;
            assert(mcorr(mc1, kc1) && kcorr(kc1, c1, ev));
            if !args_known(k, c1) {
                let i = choose|i: int| 0 <= i < k.cv.len() && !(#[trigger] k.entry[i] is Out || get(
                    c1.env, k.cv[i]) is Tag);
                assert(kvar_at(kc1, c1, ev, k.cv[i]));
                lemma_kvar_ptr(kc1.s, ktag(kc1, k.cv[i]), get(c1.env, k.cv[i]), ev.contains(k.cv[i]));
                assert(mtag(mc1, k.cv[i]) == ktag(kc1, k.cv[i]));
                assert(!margs_known(k, mc1));
            } else {
                let mcs = MCfg { stubbed: true, ..mc1 };
                let kcs = KCfg { stubbed: true, ..kc1 };
                assert(mcorr(mcs, kcs));
                assert forall|v: nat| #[trigger] kvar_at(kcs, c1, ev, v) by {
                    assert(kvar_at(kc1, c1, ev, v));
                    assert(ktag(kcs, v) == ktag(kc1, v));
                }
                assert(kcorr(kcs, c1, ev));
                assert forall|o2: MOut| #[trigger] mruns(mcs, call_stub(k) + cont, chs2.subrange(n,
                    chs2.len() as int), mws.subrange(n, mws.len() as int), o2) implies o2 is Fail by {
                    lemma_mruns_corr(mcs, kcs, c1, ev, rest, chr, mws.subrange(n, mws.len() as int),
                        o2);
                }
            }
        }
    }
}

/// **Stub soundness for the mask code Kani runs, with the check of the arguments' tags.** If some
/// run of the mask code on the program with `f`'s body fails a check (with any choices and any
/// hints the compiler gives the sites), then for some choices every run of the mask code on the
/// program with `f`'s footprint stub fails a check, whatever the hints: in the caller's prefix,
/// at the stub's check that every argument into the tracked object has a known tag, or after.
/// The hypotheses: the stub theorem's (`theorem_stub_sound`: the proof passed for this
/// placement, the body's shape, the call), the fragment `kst_oks` (protector ends through the
/// entry retags' tag locals; by `ksinv`, no pointer created from an integer is used), no
/// exposure into the tracked allocation before the call, and, at memory the body allocates, no
/// retag of it before the call. Exposures in the body and after the call are allowed.
pub proof fn theorem_stub_sound_mcode(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>,
    ev: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>, s0: WatchedState, obj: usize, off: usize,
    ne: u8, chs: Seq<u8>, mws: Seq<bool>, st0: bool)
    requires
        call_wf(k, body, pv),
        proof_ok(k, body, fresh),
        prot_closed(body),
        stmts_ok(cont, pv),
        kst_oks(pre, ev),
        st0 || noexp(pre),
        kst_oks(seg_e(k), ev),
        kst_oks(body, ev),
        kst_oks(seg_p(k), ev),
        kst_oks(cont, ev),
        fresh ==> forall|i: int| 0 <= i < pre.len() ==> !(#[trigger] pre[i] is Retag),
        minit(s0, obj, off, ne),
        chs.len() == pre.len() + call_body(k, body).len() + cont.len(),
        mws.len() == chs.len(),
        mruns(mcfgs(s0, st0), pre + (call_body(k, body) + cont), chs, mws, MOut::Fail),
    ensures
        exists|chs2: Seq<u8>| chs2.len() == pre.len() + call_stub(k).len() + cont.len()
            && #[trigger] mstub_fails(s0, st0, k, pre, cont, chs2),
{
    let n = pre.len() as int;
    let c0 = init_cfg();
    let kc0 = kcfgs(mview(s0), st0);
    lemma_mstart(s0, obj, off, ne, ev, st0);
    let sb = pre + (call_body(k, body) + cont);
    lemma_kst_oks_progs(k, body, ev, pre, cont);
    lemma_mruns_corr(mcfgs(s0, st0), kc0, c0, ev, sb, chs, mws, MOut::Fail);
    let chp = chs.subrange(0, n);
    assert(mchs(chs).subrange(0, n) =~= mchs(chp));
    if run(c0, pre, mchs(chp)) is Ok && !args_known(k, run(c0, pre, mchs(chp))->Ok_0) {
        let chs2 = chp + Seq::new((call_stub(k) + cont).len(), |i: int| 6u8);
        assert(chs2.subrange(0, n) =~= chp);
        lemma_mstub_fails(s0, obj, off, ne, k, ev, pre, cont, chs2, st0);
        assert(mstub_fails(s0, st0, k, pre, cont, chs2));
    } else {
        if fresh && run(c0, pre, mchs(chp)) is Ok {
            lemma_run_noretag(c0, pre, mchs(chp));
        }
        crate::watched_stub::theorem_stub_sound(k, body, fresh, pv, pre, cont, mchs(chs));
        let chs2m = choose|chs2: Seq<Ch>| chs2.len() == pre.len() + call_stub(k).len() + cont.len()
            && kani_fails(#[trigger] run(init_cfg(), pre + (call_stub(k) + cont), chs2));
        lemma_mchs_kchs(chs2m);
        let chs2 = kchs(chs2m);
        lemma_mstub_fails(s0, obj, off, ne, k, ev, pre, cont, chs2, st0);
        assert(mstub_fails(s0, st0, k, pre, cont, chs2));
    }
}

// =============================================================================================
// Several stubs in one harness
// =============================================================================================

/// Kani's run of a harness with several stubs (`prog(segs, last, segs.len())`), with the choices
/// `chs`, fails a check for every hint: the statements before the first stub run as the program
/// starts, no stub begun, and the rest, from the first stub's gate on, with the stub flag set
/// (`watched_fp_stub_begin`); each stub's gate is its check statements (`seg_g`).
pub open spec fn mharness_fails(s0: WatchedState, segs: Seq<crate::watched_stub_multi::Seg>,
    last: Seq<Stmt>, chs: Seq<u8>) -> bool {
    let pre = segs[0].pre;
    let rest = crate::watched_stub_own_call::call_stub_g(segs[0].k) + crate::watched_stub_multi::prog(
        segs.drop_first(), last, segs.len() - 1);
    let n = pre.len() as int;
    forall|mws: Seq<bool>, o1: MOut|
        mws.len() == chs.len() && #[trigger] mruns(mcfgs(s0, false), pre, chs.subrange(0, n),
            mws.subrange(0, n), o1) ==> match o1 {
            MOut::Fail => true,
            MOut::Stop => false,
            MOut::Ok(mc) => forall|o2: MOut| #[trigger] mruns(MCfg { stubbed: true, ..mc }, rest,
                chs.subrange(n, chs.len() as int), mws.subrange(n, mws.len() as int), o2) ==> o2
                is Fail,
        }
}

/// The harness fails in every mask run with the choices `chs` when the model's run fails as
/// Kani reports it with the model's choices.
pub proof fn lemma_mharness_fails(s0: WatchedState, obj: usize, off: usize, ne: u8,
    segs: Seq<crate::watched_stub_multi::Seg>, last: Seq<Stmt>, ev: ISet<nat>, chs: Seq<u8>)
    requires
        segs.len() > 0,
        minit(s0, obj, off, ne),
        kst_oks(crate::watched_stub_multi::prog(segs, last, segs.len() as int), ev),
        noexp(segs[0].pre),
        chs.len() == crate::watched_stub_multi::prog(segs, last, segs.len() as int).len(),
        kani_fails(run(init_cfg(), crate::watched_stub_multi::prog(segs, last, segs.len() as int),
            mchs(chs))),
    ensures mharness_fails(s0, segs, last, chs),
{
    let pre = segs[0].pre;
    let rest = crate::watched_stub_own_call::call_stub_g(segs[0].k) + crate::watched_stub_multi::prog(
        segs.drop_first(), last, segs.len() - 1);
    let pn = crate::watched_stub_multi::prog(segs, last, segs.len() as int);
    assert(pn == pre + rest);
    let n = pre.len() as int;
    let c0 = init_cfg();
    let kc0 = kcfgs(mview(s0), false);
    lemma_mstart(s0, obj, off, ne, ev, false);
    let chp = chs.subrange(0, n);
    let chr = chs.subrange(n, chs.len() as int);
    assert(chs =~= chp + chr);
    assert(mchs(chs) =~= mchs(chp) + mchs(chr));
    crate::watched_stub::lemma_run_append(c0, pre, rest, mchs(chp), mchs(chr));
    assert forall|i: int| 0 <= i < pre.len() implies kst_ok(#[trigger] pre[i], ev) by {
        assert(pn[i] == pre[i]);
    }
    assert forall|i: int| 0 <= i < rest.len() implies kst_ok(#[trigger] rest[i], ev) by {
        assert(pn[n + i] == rest[i]);
    }
    assert forall|mws: Seq<bool>, o1: MOut|
        mws.len() == chs.len() && #[trigger] mruns(mcfgs(s0, false), pre, chp, mws.subrange(0, n),
            o1) implies match o1 {
            MOut::Fail => true,
            MOut::Stop => false,
            MOut::Ok(mc) => forall|o2: MOut| #[trigger] mruns(MCfg { stubbed: true, ..mc }, rest,
                chr, mws.subrange(n, mws.len() as int), o2) ==> o2 is Fail,
        } by {
        lemma_mruns_corr(mcfgs(s0, false), kc0, c0, ev, pre, chp, mws.subrange(0, n), o1);
        if let SOut::Ok(c1) = run(c0, pre, mchs(chp)) {
            let mc1 = o1->Ok_0;
            let kc1 = krun(kc0, pre, chp)->Ok_0;
            assert(mcorr(mc1, kc1) && kcorr(kc1, c1, ev));
            let mcs = MCfg { stubbed: true, ..mc1 };
            let kcs = KCfg { stubbed: true, ..kc1 };
            assert(mcorr(mcs, kcs));
            assert forall|v: nat| #[trigger] kvar_at(kcs, c1, ev, v) by {
                assert(kvar_at(kc1, c1, ev, v));
                assert(ktag(kcs, v) == ktag(kc1, v));
            }
            assert(kcorr(kcs, c1, ev));
            assert forall|o2: MOut| #[trigger] mruns(mcs, rest, chr, mws.subrange(n, mws.len() as int),
                o2) implies o2 is Fail by {
                lemma_mruns_corr(mcs, kcs, c1, ev, rest, chr, mws.subrange(n, mws.len() as int), o2);
            }
        }
    }
}

/// **Several footprint stubs in one harness, for the mask code Kani runs.** If some run of the
/// mask code on the program with every call's body fails a check (any choices, any hints), then
/// for some choices every run of the mask code on the harness with every call replaced by its
/// stub fails a check, whatever the hints, with the stub flag as Kani sets it: from the first
/// stub's start on. The hypotheses: the stub theorem's at each call (`stubs_ok`), the fragment
/// (`kst_oks` of both programs), and no exposure before the first stub (Kani fails closed on an
/// exposure into the tracked allocation before the first stub's gate).
pub proof fn theorem_stubs_sound_mcode(segs: Seq<crate::watched_stub_multi::Seg>, last: Seq<Stmt>,
    pv: ISet<nat>, ev: ISet<nat>, s0: WatchedState, obj: usize, off: usize, ne: u8, chs: Seq<u8>,
    mws: Seq<bool>)
    requires
        segs.len() > 0,
        crate::watched_stub_multi::stubs_ok(segs, last, pv),
        kst_oks(crate::watched_stub_multi::prog(segs, last, 0), ev),
        kst_oks(crate::watched_stub_multi::prog(segs, last, segs.len() as int), ev),
        noexp(segs[0].pre),
        minit(s0, obj, off, ne),
        chs.len() == crate::watched_stub_multi::prog(segs, last, 0).len(),
        mws.len() == chs.len(),
        mruns(mcfgs(s0, false), crate::watched_stub_multi::prog(segs, last, 0), chs, mws,
            MOut::Fail),
    ensures
        exists|chs2: Seq<u8>| chs2.len() == crate::watched_stub_multi::prog(segs, last,
            segs.len() as int).len() && #[trigger] mharness_fails(s0, segs, last, chs2),
{
    let p0 = crate::watched_stub_multi::prog(segs, last, 0);
    let pn = crate::watched_stub_multi::prog(segs, last, segs.len() as int);
    let c0 = init_cfg();
    lemma_mstart(s0, obj, off, ne, ev, false);
    lemma_mruns_corr(mcfgs(s0, false), kcfgs(mview(s0), false), c0, ev, p0, chs, mws, MOut::Fail);
    crate::watched_stub_multi::theorem_stubs_sound(segs, last, pv, mchs(chs));
    let c3 = choose|chs2: Seq<Ch>| chs2.len() == pn.len() && kani_fails(#[trigger] run(c0, pn,
        chs2));
    lemma_mchs_kchs(c3);
    let chs2 = kchs(c3);
    lemma_mharness_fails(s0, obj, off, ne, segs, last, ev, chs2);
    assert(mharness_fails(s0, segs, last, chs2));
}

} // verus!
