// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Loops with contracts in runs with pointers created from integers: the paths of the check as
//! CBMC runs it, and the check once it has set `lost`.
//!
//! A path (`cfrom_i`) is theorem 28's (`cfromk`) with three changes. Its steps are theorem 25's
//! before the first head (`ph` false) and the wrappers' after it (`cnext_i`). Every head chooses
//! `unknown_exposed`, the base pass's too (`cbase_i_ok`). And once the check has set `lost`, a
//! step pass's head is the snapshot itself (`chead_p`): from then on every access, deallocation,
//! protector end and retag that reads reports, and every latch check of an iteration entered
//! before fails. The roots of a loop execution are those of the state where the path enters it
//! and of the roots of the execution around it (`rts(i, de, rc)`, with `rc` the roots of the
//! context's execution, `croots_top` at the top): an inner loop's head keeps only the slots of its
//! enclosing loop's `inits`.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{
    WatchedSlot, check_fn, step_fn, fill_fn, cand_fn, unprotect_fn, slot_empty_fn, WATCHED_OK,
    WATCHED_EXPOSED_TAG, WATCHED_UNKNOWN_TAG, WATCHED_OTHER_TAG, WATCHED_UNKNOWN,
    WATCHED_UNKNOWN_EXPOSED,
};
use crate::watched_compose::{slot_perm, slot_node, slot_ok, no_int, no_int_ev};
use crate::watched_wild::*;
use crate::watched_kspec::*;
use crate::watched_kloop::*;
use crate::watched_kwild::*;
use crate::watched_kperm::*;
use crate::watched_kinst::*;
use crate::watched_kloopr::*;
use crate::watched_kcontract::*;
use crate::watched_kbook::*;
use crate::watched_kint::*;
use crate::watched_kintev::*;
use crate::watched_kintnb::*;
use crate::watched_kintst::*;
use crate::watched_kinth::*;
use crate::watched_kloops::*;
use crate::watched_kloopsr::{CCtx, CGoal, cin, cend_of, lx_ok, cst, ccode, crs, crep, lemma_crs_prefix};
use crate::watched_kcontractr::*;
use crate::watched_kcontract6r::*;
use crate::watched_kmulti6::{CCtx6, cw_of};
use crate::watched_kdfccm::*;
use crate::watched_kcompose::{lemma_m6_bit6, kpick};
use crate::watched_kcomplete::lemma_klost_keep;

verus! {

// =============================================================================================
// The paths
// =============================================================================================

/// The check's state at `e` from `d` at `p`: theorem 25's steps before the first head, the
/// wrappers' after it.
pub open spec fn cstm(ph: bool, chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool,
    p: nat, e: nat, d: XDrv) -> XDrv {
    if ph {
        cst_i(chk, evs, rho, p, e, d)
    } else {
        cst(chk, evs, rho, p, e, d)
    }
}

/// The check from `d` at `p` reports before `e`.
pub open spec fn crepm(ph: bool, chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool,
    p: nat, e: nat, d: XDrv) -> bool {
    if ph {
        crep_i(chk, evs, rho, p, e, d)
    } else {
        crep(chk, evs, rho, p, e, d)
    }
}

/// The step pass's head at head `h` of loop execution `i`, from the snapshot `de`: from the
/// instance's choices there (`chead_i`), or, once the check has set `lost`, the snapshot itself.
pub open spec fn chead_p(tr: Seq<XDrv>, lx: Seq<Seq<nat>>, i: nat, h: int, de: XDrv,
    r: (u8, u8, u8, u8)) -> XDrv {
    let hh = chead_i(de, tr[lx[i as int][h] as int], de.tags.len() as nat, r);
    if de.s.lost {
        XDrv { s: kue(de).s, ..hh }
    } else {
        hh
    }
}

/// The roots the top context passes to the loop executions it runs: no latch reads them (the top
/// context has none), and an execution at the top has no enclosing loop whose `inits` bound its
/// own.
pub open spec fn croots_top() -> (u8, u8, u8, u8) {
    (0u8, 0u8, 0u8, 63u8)
}

/// The path of the check from `d` at `p` in context `c`, whose execution's roots are `rc`, before
/// loop execution `i`, with the heads `plan` picks, as CBMC runs the check, past the first head
/// when `ph`. With `rep`: it reports (some verdict is not `OK`, or a latch check fails). Without:
/// it reaches its context's end with every verdict `OK` and passes the latch check there.
pub open spec fn cfrom_i(evs: Seq<TEv>, tr: Seq<XDrv>, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat,
    bool)>, rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8, plan: spec_fn(nat) -> int, c: CCtx6,
        rc: (u8, u8, u8, u8),
    i: nat, p: nat, d: XDrv, rep: bool, ph: bool) -> bool
    decreases lx.len() - i, 1nat,
{
    let e = cendk(evs, lx, c);
    if i >= lx.len() {
        let r = rc;
        let ok = c.id < 0 || klatch_u(cstm(ph, chk, evs, rho, p, e, d).s, c.snap.s, c.snap.tags,
            us(c.id as nat), r.0, r.1, r.2, r.3);
        if rep {
            crepm(ph, chk, evs, rho, p, e, d) || !ok
        } else {
            !crepm(ph, chk, evs, rho, p, e, d) && ok
        }
    } else if !cink(lp, i as int, c) {
        cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, (i + 1) as nat, p, d, rep, ph)
    } else {
        let b = lx[i as int][0];
        let de = cstm(ph, chk, evs, rho, p, b, d);
        if rep {
            crepm(ph, chk, evs, rho, p, b, d) || cent_i(evs, tr, lx, lp, rts, us, rho, chk, plan,
                c, rc, i, de, true)
        } else {
            !crepm(ph, chk, evs, rho, p, b, d) && cent_i(evs, tr, lx, lp, rts, us, rho, chk, plan,
                c, rc, i, de, false)
        }
    }
}

/// The path from the entry of loop execution `i` in context `c` (whose execution's roots are `rc`),
/// with the snapshot `de` and the roots `rts(i, de, rc)`: the head `plan` picks, its check and the
/// `usable` clauses, the base pass first for a head `h >= 1` (from the snapshot with
/// `unknown_exposed` chosen), and the path from the head. Without `rep`, the path leaves the
/// execution at its last head.
pub open spec fn cent_i(evs: Seq<TEv>, tr: Seq<XDrv>, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat,
    bool)>, rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8, plan: spec_fn(nat) -> int, c: CCtx6,
        rc: (u8, u8, u8, u8),
    i: nat, de: XDrv, rep: bool) -> bool
    decreases lx.len() - i, 0nat,
{
    if i >= lx.len() {
        false
    } else {
        let ls = lx[i as int];
        let b = ls[0];
        let r = rts(i, de, rc);
        let h = plan(i);
        let hh = chead_p(tr, lx, i, h, de, r);
        let head = 0 <= h < ls.len() && khead_result(de.s, hh.s) && kusable_ok(hh.s, de.s,
            de.tags, us(i));
        let c2 = if h + 1 < ls.len() {
            CCtx6 { id: i as int, it: h, snap: de }
        } else {
            c
        };
        let rc2 = if h + 1 < ls.len() {
            rts(i, de, rc)
        } else {
            rc
        };
        let cb = CCtx6 { id: i as int, it: 0, snap: de };
        let cont = cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c2, rc2, (i + 1) as nat,
            ls[h], hh, rep, true);
        let brep = cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, cb, rts(i, de, rc),
            (i + 1) as nat, b, kue(de), true, true);
        let bpass = cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, cb, rts(i, de, rc),
            (i + 1) as nat, b, kue(de), false, true);
        &&& head
        &&& rep || h + 1 == ls.len()
        &&& if h >= 1 {
            cbase_i_ok(de, us(i), r) && if rep {
                brep || (bpass && cont)
            } else {
                bpass && cont
            }
        } else {
            cont
        }
    }
}

/// Plans that agree on the executions a path can visit give the same path.
pub proof fn lemma_cfrom_i_plan(evs: Seq<TEv>, tr: Seq<XDrv>, lx: Seq<Seq<nat>>,
    lp: Seq<(int, int)>, rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8),
    us: spec_fn(nat) -> Seq<(nat, bool)>, rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8,
    plan: spec_fn(nat) -> int, plan2: spec_fn(nat) -> int, c: CCtx6, rc: (u8, u8, u8, u8), i: nat,
        p: nat, d: XDrv,
    rep: bool, ph: bool)
    requires
        forall|x: nat| #[trigger] cvx(lp, x, c, i) ==> plan(x) == plan2(x),
    ensures
        cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, p, d, rep, ph) == cfrom_i(evs,
        tr, lx, lp, rts, us, rho, chk, plan2, c, rc, i, p, d, rep, ph),
    decreases lx.len() - i, 1nat,
{
    if i < lx.len() {
        if !cink(lp, i as int, c) {
            assert forall|x: nat| #[trigger] cvx(lp, x, c, (i + 1) as nat) implies plan(x) == plan2(
                x) by {
                lemma_cvx_mono(lp, x, c, (i + 1) as nat, i);
            }
            lemma_cfrom_i_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, plan2, c, rc,
                (i + 1) as nat, p, d, rep, ph);
        } else {
            let de = cstm(ph, chk, evs, rho, p, lx[i as int][0], d);
            lemma_cent_i_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, plan2, c, rc, i, de, rep);
        }
    }
}

/// `lemma_cfrom_i_plan` at the entry of a loop execution of the path's context.
pub proof fn lemma_cent_i_plan(evs: Seq<TEv>, tr: Seq<XDrv>, lx: Seq<Seq<nat>>,
    lp: Seq<(int, int)>, rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8),
    us: spec_fn(nat) -> Seq<(nat, bool)>, rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8,
    plan: spec_fn(nat) -> int, plan2: spec_fn(nat) -> int, c: CCtx6, rc: (u8, u8, u8, u8), i: nat,
        de: XDrv, rep: bool)
    requires
        forall|x: nat| #[trigger] cvx(lp, x, c, i) ==> plan(x) == plan2(x),
        i < lx.len(),
        cink(lp, i as int, c),
    ensures
        cent_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, de, rep) == cent_i(evs, tr, lx,
        lp, rts, us, rho, chk, plan2, c, rc, i, de, rep),
    decreases lx.len() - i, 0nat,
{
    let ls = lx[i as int];
    let b = ls[0];
    let r = rts(i, de, rc);
    assert(cvx(lp, i, c, i));
    let h = plan(i);
    assert(plan2(i) == h);
    let hh = chead_p(tr, lx, i, h, de, r);
    let cb = CCtx6 { id: i as int, it: 0, snap: de };
    assert forall|x: nat| #[trigger] cvx(lp, x, cb, (i + 1) as nat) implies plan(x) == plan2(x) by {
        lemma_cvx_nested(lp, x, i, 0, de, c, i);
    }
    lemma_cfrom_i_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, plan2, cb, rts(i, de, rc),
        (i + 1) as nat, b, kue(de), true, true);
    lemma_cfrom_i_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, plan2, cb, rts(i, de, rc),
        (i + 1) as nat, b, kue(de), false, true);
    if h + 1 < ls.len() {
        let c2 = CCtx6 { id: i as int, it: h, snap: de };
        let rc2 = rts(i, de, rc);
        assert forall|x: nat| #[trigger] cvx(lp, x, c2, (i + 1) as nat) implies plan(x) == plan2(x)
            by {
            lemma_cvx_nested(lp, x, i, h, de, c, i);
        }
        lemma_cfrom_i_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, plan2, c2, rc2, (i + 1) as nat,
            ls[h], hh, rep, true);
    } else {
        assert forall|x: nat| #[trigger] cvx(lp, x, c, (i + 1) as nat) implies plan(x) == plan2(x)
            by {
            lemma_cvx_mono(lp, x, c, (i + 1) as nat, i);
        }
        lemma_cfrom_i_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, plan2, c, rc, (i + 1) as nat,
            ls[h], hh, rep, true);
    }
}

// =============================================================================================
// The runs after a loop head
// =============================================================================================

pub proof fn lemma_crun_i_prefix(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, p: int, rs: Seq<bool>,
    rs2: Seq<bool>, d: XDrv, k: nat)
    requires
        k <= rs.len(),
        k <= rs2.len(),
        forall|q: int| 0 <= q < k ==> rs[q] == rs2[q],
    ensures
        crun_i(chk, evs, p, rs, d, k) == crun_i(chk, evs, p, rs2, d, k),
    decreases k,
{
    if k > 0 {
        lemma_crun_i_prefix(chk, evs, p, rs, rs2, d, (k - 1) as nat);
    }
}

/// One more event of the check after a loop head.
pub proof fn lemma_cst_i_step(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool,
    p: nat, u: nat, d: XDrv)
    requires
        p <= u,
    ensures
        cst_i(chk, evs, rho, p, u + 1, d) == cnext_i(chk, cst_i(chk, evs, rho, p, u, d),
            evs[u as int], rho(u)).1,
        ccode_i(chk, evs, rho, p, u, d) == cnext_i(chk, cst_i(chk, evs, rho, p, u, d), evs[u as int],
            rho(u)).0,
{
    hide(cnext_i);
    let rs1 = crs(rho, p, (u + 1 - p) as nat);
    let rs0 = crs(rho, p, (u - p) as nat);
    lemma_crs_prefix(rho, p, (u - p) as nat, (u + 1 - p) as nat);
    lemma_crun_i_prefix(chk, evs, p as int, rs0, rs1, d, (u - p) as nat);
    assert(rs1[(u - p) as int] == rho(u));
    assert(p + (u + 1 - p) - 1 == u);
}

/// A run after a loop head is its first part, then its second.
pub proof fn lemma_cst_i_split(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool,
    p: nat, q: nat, x: nat, d: XDrv)
    requires
        p <= q <= x,
    ensures
        cst_i(chk, evs, rho, p, x, d) == cst_i(chk, evs, rho, q, x, cst_i(chk, evs, rho, p, q, d)),
        forall|y: nat| q <= y < x ==> #[trigger] ccode_i(chk, evs, rho, p, y, d) == ccode_i(chk, evs,
            rho, q, y, cst_i(chk, evs, rho, p, q, d)),
    decreases x - q,
{
    hide(cnext_i);
    let dq = cst_i(chk, evs, rho, p, q, d);
    if x > q {
        let y = (x - 1) as nat;
        lemma_cst_i_split(chk, evs, rho, p, q, y, d);
        lemma_cst_i_step(chk, evs, rho, p, y, d);
        lemma_cst_i_step(chk, evs, rho, q, y, dq);
        assert forall|z: nat| q <= z < x implies #[trigger] ccode_i(chk, evs, rho, p, z, d)
            == ccode_i(chk, evs, rho, q, z, dq) by {
            if z < y {
            } else {
                assert(z == y);
            }
        }
    } else {
        lemma_cst_i_zero(chk, evs, rho, q, dq);
    }
}

/// A run after a loop head that reports in its second part reports.
pub proof fn lemma_crep_i_split(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool,
    p: nat, q: nat, x: nat, d: XDrv)
    requires
        p <= q <= x,
        crep_i(chk, evs, rho, q, x, cst_i(chk, evs, rho, p, q, d)),
    ensures
        crep_i(chk, evs, rho, p, x, d),
{
    lemma_cst_i_split(chk, evs, rho, p, q, x, d);
    let dq = cst_i(chk, evs, rho, p, q, d);
    let y = choose|y: nat| q <= y < x && #[trigger] ccode_i(chk, evs, rho, q, y, dq) != WATCHED_OK;
    assert(ccode_i(chk, evs, rho, p, y, d) != WATCHED_OK);
}

/// The state at the start of a run after a loop head.
pub proof fn lemma_cst_i_zero(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool,
    p: nat, d: XDrv)
    ensures
        cst_i(chk, evs, rho, p, p, d) == d,
{
}

// =============================================================================================
// The check once it has set `lost`
// =============================================================================================

/// An event that gives a verdict, with `n` tags made: an access, a deallocation, the protector
/// end of a tag made, or a retag that reads.
pub open spec fn cverdict(n: nat, ev: TEv) -> bool {
    match ev {
        TEv::Access(_, _) => true,
        TEv::Dealloc(_) => true,
        TEv::EndProt(t) => t < n,
        TEv::Retag(_, g) => g.covers && !new_is_cell(g),
        TEv::Expose(_) => false,
    }
}

/// The number of tags made after the event, with `n` made before.
pub open spec fn cnlen(n: nat, ev: TEv) -> nat {
    match ev {
        TEv::Retag(p, g) => if (match p {
            TPtr::Tag(q) => q < n,
            TPtr::Int => !new_is_cell(g),
            TPtr::Unknown => false,
        }) {
            n + 1
        } else {
            n
        },
        _ => n,
    }
}

/// A step of the check after a loop head makes the tags `cnlen` says and keeps the others.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cnext_i_len(chk: spec_fn(nat) -> u8, d: XDrv, ev: TEv, rs: bool)
    ensures
        cnext_i(chk, d, ev, rs).1.tags.len() == cnlen(d.tags.len() as nat, ev),
        forall|q: int| 0 <= q < d.tags.len() ==> #[trigger] cnext_i(chk, d, ev, rs).1.tags[q]
            == d.tags[q],
{
    hide(kaccess);
    hide(kdealloc);
    hide(kexpose);
    hide(kend);
    hide(cnew);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnext_i);
    match ev {
        TEv::Access(p, wr) => {
            lemma_cnext_i_access(chk, d, p, wr, rs);
        },
        TEv::Dealloc(p) => {
            lemma_cnext_i_dealloc(chk, d, p, rs);
        },
        TEv::Expose(p) => {
            lemma_cnext_i_expose(chk, d, p, rs);
        },
        TEv::EndProt(t) => {
            lemma_cnext_i_end(chk, d, t, rs);
        },
        TEv::Retag(p, g) => {
            lemma_cnext_i_retag(chk, d, p, g, rs);
            let ck = cptag(d, p, rs);
            let rd = cread(d.s, ck, g);
            let n = d.tags.len() as nat;
            lemma_cnew_parts(chk(n), d, ck, p, g, rd.1);
        },
    }
}

/// A step of the instance makes the tags `cnlen` says.
pub proof fn lemma_xstep_len(ch: spec_fn(nat) -> u8, d: XDrv, ev: TEv, code: u8, d2: XDrv)
    requires
        xstep(ch, d, ev, code, d2),
    ensures
        d2.tags.len() == cnlen(d.tags.len() as nat, ev),
{
    hide(kaccess);
    hide(kdealloc);
    hide(kexpose);
    hide(kend);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
}

/// Once the check has set `lost`, every verdict is not `OK`, and `lost` stays.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_clost_step(chk: spec_fn(nat) -> u8, d: XDrv, ev: TEv, rs: bool)
    requires
        d.s.lost,
    ensures
        cverdict(d.tags.len() as nat, ev) == (cnext_i(chk, d, ev, rs).0 != WATCHED_OK),
        cnext_i(chk, d, ev, rs).1.s.lost,
{
    hide(kaccess);
    hide(kdealloc);
    hide(kexpose);
    hide(kend);
    hide(cnew);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnext_i);
    lemma_klost(d.s);
    assert(WATCHED_UNKNOWN != WATCHED_OK);
    match ev {
        TEv::Access(p, wr) => {
            lemma_cnext_i_access(chk, d, p, wr, rs);
        },
        TEv::Dealloc(p) => {
            lemma_cnext_i_dealloc(chk, d, p, rs);
        },
        TEv::Expose(p) => {
            lemma_cnext_i_expose(chk, d, p, rs);
            let ck = cptag(d, p, rs);
            lemma_kexpose_bx(d.s, ck, true);
        },
        TEv::EndProt(t) => {
            lemma_cnext_i_end(chk, d, t, rs);
            if t < d.tags.len() {
                assert(kmany(d.s).lost);
                lemma_klost(kmany(d.s));
            }
        },
        TEv::Retag(p, g) => {
            lemma_cnext_i_retag(chk, d, p, g, rs);
            let ck = cptag(d, p, rs);
            let rd = cread(d.s, ck, g);
            let n = d.tags.len() as nat;
            assert(rd.1.lost);
            lemma_cnew_parts(chk(n), d, ck, p, g, rd.1);
            assert(cnew(chk(n), d, ck, p, g, rd.1).s.lost) by {
                reveal(knb_state);
            }
        },
    }
}

/// `fill_fn` keeps `kraw2` and the head's consistency of a filled slot.
pub proof fn lemma_khc_fill_fn(x: WatchedSlot, pick: bool, anc: u8, tree: u8, covers: bool,
    interior: bool, is_shared: bool, is_protected: bool, is_strong: bool, aw: bool)
    requires
        kraw2(x),
        x.chosen ==> khc(x),
        pick ==> !x.chosen,
        interior ==> !is_shared,
    ensures
        kraw2(fill_fn(x, pick, anc, tree, covers, interior, is_shared, is_protected, is_strong, aw)),
        fill_fn(x, pick, anc, tree, covers, interior, is_shared, is_protected, is_strong, aw).chosen
            ==> khc(fill_fn(x, pick, anc, tree, covers, interior, is_shared, is_protected,
            is_strong, aw)),
{
    reveal(fill_fn);
}

/// A slot a retag fills has the head's consistency; the others stay.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ckhc_fill(d: XDrv, ck: u8, g: Retag, chn: u8, j: int)
    requires
        ckhc(d),
        0 <= j < 6,
    ensures
        kraw2(kslot(cnb_state(d.s, ck, g, chn), j)),
        kslot(cnb_state(d.s, ck, g, chn), j).chosen ==> khc(kslot(cnb_state(d.s, ck, g, chn), j)),
{
    hide(knb_plan);
    hide(knb_state);
    hide(khc);
    let s = d.s;
    let pl = cnb_plan(s, ck, g, chn);
    lemma_knb_slot_j(s, ck, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chn, true, j);
    lemma_knb_pick_free(s, ck, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        chn, true, j);
    assert(pl.interior ==> !(g.is_shared && !pl.is_cell)) by {
        reveal(knb_plan);
    }
    assert(kraw2(kslot(s, j))) by {
        assert(kslot(s, 0) == s.w && kslot(s, 1) == s.t && kslot(s, 2) == s.e1 && kslot(s, 3)
            == s.e2 && kslot(s, 4) == s.e3 && kslot(s, 5) == s.e4);
    }
    lemma_khc_fill_fn(kslot(s, j), kpick(pl, j), pl.anc, pl.tree, g.covers && !pl.is_cell,
        pl.interior, g.is_shared && !pl.is_cell, g.is_protected && !pl.is_cell, g.is_strong,
        s.any_write);
}

/// An event that gives no verdict reports `OK`.
pub proof fn lemma_cnext_i_nv_ok(chk: spec_fn(nat) -> u8, d: XDrv, ev: TEv, rs: bool)
    requires
        !cverdict(d.tags.len() as nat, ev),
    ensures
        cnext_i(chk, d, ev, rs).0 == WATCHED_OK,
{
    hide(kaccess);
    hide(kdealloc);
    hide(kexpose);
    hide(kend);
    hide(cnew);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnext_i);
    match ev {
        TEv::Expose(p) => {
            lemma_cnext_i_expose(chk, d, p, rs);
        },
        TEv::EndProt(t) => {
            lemma_cnext_i_end(chk, d, t, rs);
        },
        TEv::Retag(p, g) => {
            lemma_cnext_i_retag(chk, d, p, g, rs);
        },
        _ => {},
    }
}

/// A verdict `OK` after a loop head, with `unknown_exposed` chosen: the check had not set
/// `lost`, and does not set it (a retag that reads through a parent `kwild_parent` names does
/// not report `OK`).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cnext_i_nolost(chk: spec_fn(nat) -> u8, d: XDrv, ev: TEv, rs: bool)
    requires
        d.s.unknown_exposed,
        cverdict(d.tags.len() as nat, ev),
        cnext_i(chk, d, ev, rs).0 == WATCHED_OK,
    ensures
        !d.s.lost,
        !cnext_i(chk, d, ev, rs).1.s.lost,
{
    hide(kaccess);
    hide(kdealloc);
    hide(kexpose);
    hide(kend);
    hide(cnew);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnext_i);
    if d.s.lost {
        lemma_clost_step(chk, d, ev, rs);
    }
    match ev {
        TEv::Access(p, wr) => {
            lemma_cnext_i_access(chk, d, p, wr, rs);
            lemma_klost_keep(d.s, cptag(d, p, rs), wr, true, true);
        },
        TEv::Dealloc(p) => {
            lemma_cnext_i_dealloc(chk, d, p, rs);
            lemma_klost_keep(d.s, cptag(d, p, rs), true, true, true);
        },
        TEv::Expose(p) => {},
        TEv::EndProt(t) => {
            lemma_cnext_i_end(chk, d, t, rs);
            lemma_klost_keep(kmany(d.s), d.tags[t as int], false, true, true);
        },
        TEv::Retag(p, g) => {
            lemma_cnext_i_retag(chk, d, p, g, rs);
            let ck = cptag(d, p, rs);
            let rd = cread(d.s, ck, g);
            let n = d.tags.len() as nat;
            assert(rd == kaccess(d.s, ck, false, true));
            assert(rd.0 == WATCHED_OK);
            lemma_klost_keep(d.s, ck, false, true, true);
            assert(!kwild_parent(d.s, ck)) by {
                reveal(kaccess);
                assert(WATCHED_UNKNOWN != WATCHED_OK && WATCHED_UNKNOWN_EXPOSED != WATCHED_OK);
            }
            assert(ck != WATCHED_EXPOSED_TAG) by {
                reveal(kaccess);
                assert(WATCHED_UNKNOWN != WATCHED_OK && WATCHED_UNKNOWN_EXPOSED != WATCHED_OK);
            }
            lemma_cnew_parts(chk(n), d, ck, p, g, rd.1);
            assert(!cnew(chk(n), d, ck, p, g, rd.1).s.lost) by {
                reveal(knb_state);
                reveal(knb_plan);
            }
        },
    }
}

/// An event that gives no verdict keeps the head's consistency.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_ckhc_nv_step(chk: spec_fn(nat) -> u8, d: XDrv, ev: TEv, rs: bool)
    requires
        ckhc(d),
        !cverdict(d.tags.len() as nat, ev),
    ensures
        ckhc(cnext_i(chk, d, ev, rs).1),
{
    hide(kaccess);
    hide(kdealloc);
    hide(kexpose);
    hide(kend);
    hide(cnew);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnext_i);
    hide(khc);
    hide(cnb_state);
    let d2 = cnext_i(chk, d, ev, rs).1;
    lemma_cnext_i_nv_ok(chk, d, ev, rs);
    lemma_cnext_i_moves(chk, d, ev, rs);
    match ev {
        TEv::Access(p, wr) => {},
        TEv::Dealloc(p) => {},
        TEv::Expose(p) => {
            lemma_cnext_i_expose(chk, d, p, rs);
            let ck = cptag(d, p, rs);
            lemma_kexpose_bx(d.s, ck, true);
            let st = cexp_state(d, ck, kexpose(d.s, ck, true).0);
            assert(kbx(st, d.s)) by {
                if !kexpose(d.s, ck, true).0 {
                    lemma_kbx_refl(d.s);
                }
            }
            assert(d2.s == st);
            assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(d2.s, j).chosen implies khc(
                kslot(d2.s, j)) by {
                assert(sbx(kslot(st, j), kslot(d.s, j))) by {
                    assert(kslot(st, 0) == st.w && kslot(st, 1) == st.t && kslot(st, 2) == st.e1
                        && kslot(st, 3) == st.e2 && kslot(st, 4) == st.e3 && kslot(st, 5) == st.e4);
                    assert(kslot(d.s, 0) == d.s.w && kslot(d.s, 1) == d.s.t && kslot(d.s, 2)
                        == d.s.e1 && kslot(d.s, 3) == d.s.e2 && kslot(d.s, 4) == d.s.e3 && kslot(
                        d.s, 5) == d.s.e4);
                }
                assert(khc(kslot(d.s, j)));
                reveal(khc);
            }
        },
        TEv::EndProt(t) => {
            lemma_cnext_i_end(chk, d, t, rs);
            assert(d2 == d);
        },
        TEv::Retag(p, g) => {
            lemma_cnext_i_retag(chk, d, p, g, rs);
            let ck = cptag(d, p, rs);
            let rd = cread(d.s, ck, g);
            let n = d.tags.len() as nat;
            assert(rd.1 == d.s);
            lemma_cnew_parts(chk(n), d, ck, p, g, rd.1);
            let s2 = cnb_state(d.s, ck, g, chk(n));
            assert(d2.s == s2 || d2.s == KState { lost: true, ..s2 });
            assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(d2.s, j).chosen implies khc(
                kslot(d2.s, j)) by {
                assert(kslot(d2.s, j) == kslot(s2, j)) by {
                    assert(kslot(s2, 0) == s2.w && kslot(s2, 1) == s2.t && kslot(s2, 2) == s2.e1
                        && kslot(s2, 3) == s2.e2 && kslot(s2, 4) == s2.e3 && kslot(s2, 5) == s2.e4);
                    assert(kslot(d2.s, 0) == d2.s.w && kslot(d2.s, 1) == d2.s.t && kslot(d2.s, 2)
                        == d2.s.e1 && kslot(d2.s, 3) == d2.s.e2 && kslot(d2.s, 4) == d2.s.e3
                        && kslot(d2.s, 5) == d2.s.e4);
                }
                lemma_ckhc_fill(d, ck, g, chk(n), j);
            }
        },
    }
}

/// Once the check has set `lost`, an event that gives no verdict keeps the head's consistency.
pub proof fn lemma_ckhc_lost_step(chk: spec_fn(nat) -> u8, d: XDrv, ev: TEv, rs: bool)
    requires
        d.s.lost,
        ckhc(d),
        !cverdict(d.tags.len() as nat, ev),
    ensures
        ckhc(cnext_i(chk, d, ev, rs).1),
{
    lemma_ckhc_nv_step(chk, d, ev, rs);
}

// =============================================================================================
// The runs once the check has set `lost`
// =============================================================================================

/// The instance makes the tags `cnlen` says on `p..e`.
pub open spec fn clens(evs: Seq<TEv>, tr: Seq<XDrv>, p: nat, e: nat) -> bool {
    forall|q: int|
        p <= q < e ==> tr[q + 1].tags.len() == cnlen(tr[q].tags.len() as nat, #[trigger] evs[q])
}

/// A run from a state that has set `lost`, with every verdict `OK`: it keeps `lost` and the
/// head's consistency, and makes the tags the instance makes.
pub proof fn lemma_clost_run(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool,
    tr: Seq<XDrv>, p: nat, e: nat, d: XDrv)
    requires
        d.s.lost,
        ckhc(d),
        p <= e,
        forall|q: nat| p <= q < e ==> #[trigger] ccode_i(chk, evs, rho, p, q, d) == WATCHED_OK,
    ensures
        cst_i(chk, evs, rho, p, e, d).s.lost,
        ckhc(cst_i(chk, evs, rho, p, e, d)),
        clens(evs, tr, p, e) && d.tags.len() == tr[p as int].tags.len() ==> cst_i(chk, evs, rho, p,
            e, d).tags.len() == tr[e as int].tags.len(),
    decreases e - p,
{
    hide(cnext_i);
    hide(ckhc);
    if e > p {
        let u = (e - 1) as nat;
        lemma_clost_run(chk, evs, rho, tr, p, u, d);
        lemma_cst_i_step(chk, evs, rho, p, u, d);
        let du = cst_i(chk, evs, rho, p, u, d);
        assert(ccode_i(chk, evs, rho, p, u, d) == WATCHED_OK);
        lemma_clost_step(chk, du, evs[u as int], rho(u));
        lemma_ckhc_lost_step(chk, du, evs[u as int], rho(u));
        lemma_cnext_i_len(chk, du, evs[u as int], rho(u));
        if clens(evs, tr, p, e) && d.tags.len() == tr[p as int].tags.len() {
            assert(clens(evs, tr, p, u));
            assert(tr[u as int + 1].tags.len() == cnlen(tr[u as int].tags.len() as nat, evs[u as int]));
        }
    }
}

/// A run from a state that has set `lost` reports at an event that gives a verdict, or before.
pub proof fn lemma_clost_rep(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool,
    tr: Seq<XDrv>, p: nat, v: nat, d: XDrv)
    requires
        d.s.lost,
        ckhc(d),
        p <= v,
        clens(evs, tr, p, v),
        d.tags.len() == tr[p as int].tags.len(),
        cverdict(tr[v as int].tags.len() as nat, evs[v as int]),
    ensures
        crep_i(chk, evs, rho, p, v + 1, d),
{
    hide(cnext_i);
    hide(ckhc);
    hide(cst_i);
    if crep_i(chk, evs, rho, p, v, d) {
        let q = choose|q: nat| p <= q < v && #[trigger] ccode_i(chk, evs, rho, p, q, d) != WATCHED_OK;
        assert(p <= q < v + 1);
    } else {
        assert forall|q: nat| p <= q < v implies #[trigger] ccode_i(chk, evs, rho, p, q, d)
            == WATCHED_OK by {}
        lemma_clost_run(chk, evs, rho, tr, p, v, d);
        lemma_cst_i_step(chk, evs, rho, p, v, d);
        let dv = cst_i(chk, evs, rho, p, v, d);
        lemma_clost_step(chk, dv, evs[v as int], rho(v));
        assert(ccode_i(chk, evs, rho, p, v, d) != WATCHED_OK);
    }
}

/// A run from a state that has set `lost` to a latch, against a snapshot that has not, reports
/// or fails the latch check.
pub proof fn lemma_clost_latch(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool,
    tr: Seq<XDrv>, p: nat, e: nat, d: XDrv, snap: XDrv, usi: Seq<(nat, bool)>, r: (u8, u8, u8, u8))
    requires
        d.s.lost,
        ckhc(d),
        p <= e,
        !snap.s.lost,
    ensures
        crep_i(chk, evs, rho, p, e, d) || !klatch_u(cst_i(chk, evs, rho, p, e, d).s, snap.s,
            snap.tags, usi, r.0, r.1, r.2, r.3),
{
    hide(cnext_i);
    hide(ckhc);
    hide(cst_i);
    if !crep_i(chk, evs, rho, p, e, d) {
        assert forall|q: nat| p <= q < e implies #[trigger] ccode_i(chk, evs, rho, p, q, d)
            == WATCHED_OK by {}
        lemma_clost_run(chk, evs, rho, tr, p, e, d);
    }
}

// =============================================================================================
// The paths once the check has set `lost`
// =============================================================================================

/// The path from `d` at `p` in context `c`, before loop execution `i`, has set `lost` and can
/// reach its goal: an event that gives a verdict (kind 0), the context's latch, against a
/// snapshot that has not set `lost` (kind 1), or the context's end, for a base pass (kind 3).
pub open spec fn clinv(evs: Seq<TEv>, tr: Seq<XDrv>, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    c: CCtx6, i: nat, p: nat, d: XDrv, g: CGoal) -> bool {
    let e = cendk(evs, lx, c);
    &&& d.s.lost
    &&& ckhc(d)
    &&& lx_ok(evs, lx, lp)
    &&& p <= e
    &&& (c.id < 0 ==> c.it == 0)
    &&& (c.id >= 0 ==> c.id < i && c.id < lx.len() && 0 <= c.it && c.it + 1 < lx[c.id].len()
        && lx[c.id][c.it] <= p)
    &&& forall|i2: int| i <= i2 < lx.len() && #[trigger] cink(lp, i2, c) ==> p <= lx[i2][0]
    &&& g.kind == 0u8 || g.kind == 1u8 || g.kind == 3u8
    &&& g.kind == 0u8 ==> p <= g.pos < e && clens(evs, tr, p, g.pos) && d.tags.len() == tr[
        p as int].tags.len() && cverdict(tr[g.pos as int].tags.len() as nat, evs[g.pos as int])
    &&& g.kind == 1u8 ==> c.id >= 0 && !c.snap.s.lost
    &&& g.kind == 3u8 ==> c.id >= 0 && g.pos == e
}

/// The state with `unknown_exposed` chosen keeps `lost` and the head's consistency.
pub proof fn lemma_kue_lost(d: XDrv)
    requires
        ckhc(d),
    ensures
        ckhc(kue(d)),
        kue(d).s.lost == d.s.lost,
        kue(d).tags == d.tags,
{
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kslot(kue(d).s, j) == kslot(d.s, j) by {}
}

/// The head's consistency of a state is that of the state with `unknown_exposed` chosen.
pub proof fn lemma_kue_ckhc(d: XDrv)
    ensures
        ckhc(kue(d)) == ckhc(d),
        forall|j: int| 0 <= j < 6 ==> #[trigger] kslot(kue(d).s, j) == kslot(d.s, j),
        kue(d).tags == d.tags,
        kue(d).s.lost == d.s.lost,
{
    let k = kue(d);
    assert(k.s.w == d.s.w && k.s.t == d.s.t && k.s.e1 == d.s.e1 && k.s.e2 == d.s.e2 && k.s.e3
        == d.s.e3 && k.s.e4 == d.s.e4);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kslot(k.s, j) == kslot(d.s, j) by {}
    assert(kall_raw2(k.s) == kall_raw2(d.s));
    if ckhc(d) {
        assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(k.s, j).chosen implies khc(kslot(k.s,
            j)) by {
            assert(kslot(k.s, j) == kslot(d.s, j));
        }
    }
    if ckhc(k) {
        assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(d.s, j).chosen implies khc(kslot(d.s,
            j)) by {
            assert(kslot(k.s, j) == kslot(d.s, j));
        }
    }
}

/// A path that has set `lost`, with a goal it can reach, has a plan with which it reports, or,
/// for the end of a base pass, reports or passes its latch check.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_clost_main(evs: Seq<TEv>, tr: Seq<XDrv>, lx: Seq<Seq<nat>>,
    lp: Seq<(int, int)>, rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8),
    us: spec_fn(nat) -> Seq<(nat, bool)>, rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8,
    c: CCtx6, rc: (u8, u8, u8, u8), i: nat, p: nat, d: XDrv,
        g: CGoal) -> (plan: spec_fn(nat) -> int)
    requires
        clinv(evs, tr, lx, lp, c, i, p, d, g),
    ensures
        cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, p, d, true,
        true) || (g.kind == 3u8
            && cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, p, d, false, true)),
    decreases lx.len() - i, 2nat,
{
    hide(clinv);
    hide(cst_i);
    hide(ccode_i);
    hide(klatch_u);
    hide(cnext_i);
    hide(ckhc);
    hide(cent_i);
    if i >= lx.len() {
        let e = cendk(evs, lx, c);
        assert(d.s.lost && ckhc(d) && p <= e && (g.kind == 0u8 || g.kind == 1u8 || g.kind == 3u8))
            by {
            reveal(clinv);
        }
        if g.kind == 0u8 {
            assert(p <= g.pos < e && clens(evs, tr, p, g.pos) && d.tags.len() == tr[
                p as int].tags.len() && cverdict(tr[g.pos as int].tags.len() as nat,
                evs[g.pos as int])) by {
                reveal(clinv);
            }
            lemma_clost_rep(chk, evs, rho, tr, p, g.pos, d);
            let q = choose|q: nat|
                p <= q < g.pos + 1 && #[trigger] ccode_i(chk, evs, rho, p, q, d) != WATCHED_OK;
            assert(p <= q < e);
        } else if g.kind == 1u8 {
            assert(c.id >= 0 && !c.snap.s.lost) by {
                reveal(clinv);
            }
            let r = rc;
            lemma_clost_latch(chk, evs, rho, tr, p, e, d, c.snap, us(c.id as nat), r);
        } else {
            assert(c.id >= 0) by {
                reveal(clinv);
            }
        }
        |x: nat| 0int
    } else if !cink(lp, i as int, c) {
        assert(clinv(evs, tr, lx, lp, c, (i + 1) as nat, p, d, g)) by {
            reveal(clinv);
        }
        lemma_clost_main(evs, tr, lx, lp, rts, us, rho, chk, c, rc, (i + 1) as nat, p, d, g)
    } else {
        lemma_clost_loop(evs, tr, lx, lp, rts, us, rho, chk, c, rc, i, p, d, g)
    }
}

/// `lemma_clost_main` at a loop execution of the path's context.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_clost_loop(evs: Seq<TEv>, tr: Seq<XDrv>, lx: Seq<Seq<nat>>,
    lp: Seq<(int, int)>, rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8),
    us: spec_fn(nat) -> Seq<(nat, bool)>, rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8,
    c: CCtx6, rc: (u8, u8, u8, u8), i: nat, p: nat, d: XDrv,
        g: CGoal) -> (plan: spec_fn(nat) -> int)
    requires
        clinv(evs, tr, lx, lp, c, i, p, d, g),
        i < lx.len(),
        cink(lp, i as int, c),
    ensures
        cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, p, d, true,
        true) || (g.kind == 3u8
            && cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, p, d, false, true)),
    decreases lx.len() - i, 1nat,
{
    hide(cst_i);
    hide(ccode_i);
    hide(klatch_u);
    hide(cnext_i);
    hide(ckhc);
    let ls = lx[i as int];
    let b = ls[0];
    let n = ls.len();
    let e = cendk(evs, lx, c);
    assert(lx_ok(evs, lx, lp));
    assert(cheads(evs, ls));
    assert(p <= b);
    if g.kind == 0u8 && g.pos < b {
        lemma_clost_rep(chk, evs, rho, tr, p, g.pos, d);
        let q = choose|q: nat|
            p <= q < g.pos + 1 && #[trigger] ccode_i(chk, evs, rho, p, q, d) != WATCHED_OK;
        assert(p <= q < b);
        return |x: nat| 0int;
    }
    if crep_i(chk, evs, rho, p, b, d) {
        return |x: nat| 0int;
    }
    assert forall|q: nat| p <= q < b implies #[trigger] ccode_i(chk, evs, rho, p, q, d)
        == WATCHED_OK by {}
    lemma_clost_run(chk, evs, rho, tr, p, b, d);
    let de = cst_i(chk, evs, rho, p, b, d);
    assert(ls[n - 1] <= e) by {
        if c.id >= 0 {
            assert(lp[i as int].0 >= 0);
        }
    }
    assert(b <= ls[n - 1]) by {
        if n > 1 {
            assert(ls[0] < ls[n - 1]);
        }
    }
    if g.kind == 0u8 {
        assert(clens(evs, tr, b, g.pos));
        assert(clens(evs, tr, p, b));
    }
    assert forall|i2: int| i <= i2 < lx.len() && #[trigger] cink(lp, i2, c) implies b <= lx[i2][0]
        by {
        if i2 > i {
            assert(lp[i as int] == lp[i2]);
            assert(ls[n - 1] <= lx[i2][0]);
        }
    }
    assert(clinv(evs, tr, lx, lp, c, i, b, de, g));
    let plan = lemma_clost_ent(evs, tr, lx, lp, rts, us, rho, chk, c, rc, i, de, g);
    assert(cstm(true, chk, evs, rho, p, b, d) == de);
    assert(crepm(true, chk, evs, rho, p, b, d) == crep_i(chk, evs, rho, p, b, d));
    assert(cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, p, d, true,
        true) == (crep_i(chk,
        evs, rho, p, b, d) || cent_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, de,
            true)));
    assert(cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, p, d, false,
        true) == (!crep_i(
        chk, evs, rho, p, b, d) && cent_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, de,
        false)));
    plan
}

/// `lemma_clost_main` at the entry of a loop execution, with the snapshot `de`.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
pub proof fn lemma_clost_ent(evs: Seq<TEv>, tr: Seq<XDrv>, lx: Seq<Seq<nat>>,
    lp: Seq<(int, int)>, rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8),
    us: spec_fn(nat) -> Seq<(nat, bool)>, rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8,
    c: CCtx6, rc: (u8, u8, u8, u8), i: nat, de: XDrv, g: CGoal) -> (plan: spec_fn(nat) -> int)
    requires
        i < lx.len(),
        cink(lp, i as int, c),
        clinv(evs, tr, lx, lp, c, i, lx[i as int][0], de, g),
    ensures
        cent_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, de, true) || (g.kind == 3u8
            && cent_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, de, false)),
    decreases lx.len() - i, 0nat,
{
    hide(cst_i);
    hide(ccode_i);
    hide(klatch_u);
    hide(cnext_i);
    hide(ckhc);
    hide(clinv);
    hide(cbase_i_ok);
    hide(khead_result);
    hide(kusable_ok);
    hide(chead_i);
    let ls = lx[i as int];
    let b = ls[0];
    let n = ls.len();
    let e = cendk(evs, lx, c);
    assert(de.s.lost && ckhc(de) && lx_ok(evs, lx, lp) && b <= e && (g.kind == 0u8 || g.kind == 1u8
        || g.kind == 3u8) && (c.id < 0 ==> c.it == 0) && (c.id >= 0 ==> c.id < i && c.id < lx.len()
        && 0 <= c.it && c.it + 1 < lx[c.id].len() && lx[c.id][c.it] <= b)) by {
        reveal(clinv);
    }
    assert(cheads(evs, ls));
    assert(ls[n - 1] <= e) by {
        if c.id >= 0 {
            assert(lp[i as int].0 >= 0);
        }
    }
    let h: int = if g.kind == 0u8 {
        assert(b <= g.pos < e) by {
            reveal(clinv);
        }
        lemma_cfind_seg(ls, g.pos, 0)
    } else {
        n - 1
    };
    assert(0 <= h < n);
    assert(b <= ls[h]) by {
        if h > 0 {
            assert(ls[0] < ls[h]);
        }
    }
    let r = rts(i, de, rc);
    let hh = chead_p(tr, lx, i, h, de, r);
    lemma_cbase_i(de, us(i), r);
    assert(khead_result(de.s, kue(de).s) && kusable_ok(kue(de).s, de.s, de.tags, us(i))) by {
        reveal(cbase_i_ok);
    }
    assert(hh.s == kue(de).s);
    lemma_kue_lost(de);
    assert(ckhc(hh)) by {
        reveal(ckhc);
        assert forall|j: int| 0 <= j < 6 implies #[trigger] kslot(hh.s, j) == kslot(kue(de).s, j)
            by {}
        assert(ckhc(kue(de)));
    }
    assert(hh.tags.len() == tr[ls[h] as int].tags.len()) by {
        reveal(chead_i);
    }
    let c2 = if h + 1 < n {
        CCtx6 { id: i as int, it: h, snap: de }
    } else {
        c
    };
    let rc2 = if h + 1 < n {
        rts(i, de, rc)
    } else {
        rc
    };
    let cb = CCtx6 { id: i as int, it: 0, snap: de };
    // The path from the head.
    assert(clinv(evs, tr, lx, lp, c2, (i + 1) as nat, ls[h], hh, g)) by {
        reveal(clinv);
        assert(ls[h] <= cendk(evs, lx, c2)) by {
            if h + 1 < n {
                assert(ls[h] < ls[h + 1]);
            }
        }
        if h + 1 < n {
            assert forall|i2: int|
                (i + 1) as nat <= i2 < lx.len() && #[trigger] cink(lp, i2, c2) implies ls[h]
                <= lx[i2][0] by {
                assert(lp[i2].0 == i as int && lp[i2].1 == h);
            }
        } else {
            assert forall|i2: int|
                (i + 1) as nat <= i2 < lx.len() && #[trigger] cink(lp, i2, c2) implies ls[h]
                <= lx[i2][0] by {
                assert(lp[i as int] == lp[i2]);
            }
        }
        if g.kind == 0u8 {
            assert(clens(evs, tr, ls[h], g.pos));
        }
    }
    let sub = lemma_clost_main(evs, tr, lx, lp, rts, us, rho, chk, c2, rc2, (i + 1) as nat, ls[h],
        hh, g);
    // The base pass, for a later head.
    let gb = CGoal { kind: 3u8, pos: ls[1], t: 0 };
    let pb: spec_fn(nat) -> int = if h >= 1 {
        assert(ls[0] < ls[1]);
        assert(clinv(evs, tr, lx, lp, cb, (i + 1) as nat, b, kue(de), gb)) by {
            reveal(clinv);
            assert(cendk(evs, lx, cb) == ls[1]);
            assert forall|i2: int|
                (i + 1) as nat <= i2 < lx.len() && #[trigger] cink(lp, i2, cb) implies b <= lx[i2][0]
                by {
                assert(lp[i2].0 == i as int && lp[i2].1 == 0);
            }
        }
        lemma_clost_main(evs, tr, lx, lp, rts, us, rho, chk, cb, rts(i, de, rc), (i + 1) as nat, b,
            kue(de), gb)
    } else {
        |x: nat| 0int
    };
    let plan = |x: nat|
        if x == i {
            h
        } else if h >= 1 && cvx(lp, x, cb, (i + 1) as nat) {
            pb(x)
        } else {
            sub(x)
        };
    if h >= 1 {
        assert forall|x: nat| #[trigger] cvx(lp, x, cb, (i + 1) as nat) implies plan(x) == pb(x) by {
            lemma_cvx_ge(lp, x, cb, (i + 1) as nat);
        }
        lemma_cfrom_i_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, pb, cb, rts(i, de, rc),
            (i + 1) as nat, b, kue(de), true, true);
        lemma_cfrom_i_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, pb, cb, rts(i, de, rc),
            (i + 1) as nat, b, kue(de), false, true);
    }
    assert forall|x: nat| #[trigger] cvx(lp, x, c2, (i + 1) as nat) implies plan(x) == sub(x) by {
        lemma_cvx_ge(lp, x, c2, (i + 1) as nat);
        if h >= 1 && cvx(lp, x, cb, (i + 1) as nat) {
            if h + 1 < n {
                lemma_cvx_disj_iter(lp, x, i, 0, h, de, de);
            } else {
                assert(c.id < i) by {
                    reveal(clinv);
                }
                lemma_cvx_disj_exit(lp, x, i, 0, de, c);
            }
        }
    }
    lemma_cfrom_i_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, sub, c2, rc2, (i + 1) as nat,
        ls[h], hh, true, true);
    lemma_cfrom_i_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, sub, c2, rc2, (i + 1) as nat,
        ls[h], hh, false, true);
    assert(plan(i) == h);
    assert(cbase_i_ok(de, us(i), r));
    reveal(cent_i);
    plan
}

} // verus!
