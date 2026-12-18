// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The frame model: the calls and returns of a run, as `check_aliasing.rs` instruments them,
//! and the hypotheses of theorems 16 to 23 that follow from them.
//!
//! A call is a frame `Frame { lo, ent, ret, hi }` over the run's events. Its events and its
//! callees' are `lo..hi`. Its entry, `lo..ent`, holds its entry retags, the only retags that
//! protect (`entry_retags`, the only retags with `is_protected`); the entry code runs before
//! every other instrumented instruction of the function. Its callees run in its body,
//! `ent..ret`. Its return, `ret..hi`, is the protector ends of the `Return` terminator
//! (`Action::EndProtector` for each of `protector_tags`): it ends the protector of every tag of
//! its entry that is still protected, and nothing else. Calls nest (`frames_ok`). A loop's heads
//! are positions of one frame's own code (`fheads`): after its entry (the start block has no
//! predecessor), before its return (a return block is in no loop), and where only that frame
//! and its callers are open (the loop's blocks are the frame's).
//!
//! - `lemma_frames_cl2` and `lemma_frames_cl4`: L2 and L4, the hypotheses of theorems 22 and 23
//!   on the loop.
//! - `lemma_frames_a5`: A5, the hypothesis of theorems 16 to 23 on protector ends.
//! - `theorem_kno_false_alarm_frames`, `theorem_kcomplete_frames`,
//!   `theorem_kcomplete_noexp_frames`, `theorem_kcontract_frames` and
//!   `theorem_kcontract6_frames`: theorems 18, 19, 20, 22 and 23 with the frame model in place of
//!   those hypotheses.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::WATCHED_OK;
use crate::watched_compose::no_int;
use crate::watched_wild::*;
use crate::watched_kspec::*;
use crate::watched_kwild::*;
use crate::watched_kperm::*;
use crate::watched_kalarm::*;
use crate::watched_kcomplete::*;
use crate::watched_kinst::*;
use crate::watched_knoexp::*;
use crate::watched_kcontractr::*;
use crate::watched_kcontract6r::*;

verus! {

// =============================================================================================
// The frames of a run
// =============================================================================================

/// A call: its events and its callees' are `lo..hi`, its entry `lo..ent`, its body (where its
/// callees run) `ent..ret`, its return `ret..hi`. A call that has not returned has `hi` at or
/// past the end of the run.
pub struct Frame {
    pub lo: nat,
    pub ent: nat,
    pub ret: nat,
    pub hi: nat,
}

/// `f` runs in `g`'s body: `g` calls it, directly or not.
pub open spec fn fbody(g: Frame, f: Frame) -> bool {
    g.ent <= f.lo && f.hi <= g.ret
}

/// Tag `q` was created by frame `f`'s entry and is protected after it.
pub open spec fn fentry_prot(evs: Seq<TEv>, f: Frame, q: nat) -> bool {
    &&& tree_ok(evs.take(f.ent as int))
    &&& tree_run(evs.take(f.lo as int))->Ok_0.count <= q
    &&& q < tree_run(evs.take(f.ent as int))->Ok_0.count
    &&& tree_run(evs.take(f.ent as int))->Ok_0.nodes[q].protected
}

/// Frame `f`'s return ends the protector of tag `q`.
pub open spec fn fends(evs: Seq<TEv>, f: Frame, q: nat) -> bool {
    exists|m: int| f.ret <= m < f.hi && #[trigger] evs[m] == TEv::EndProt(q)
}

/// The frames `fs` of the run `evs`, as the instrumentation makes them: calls nest; only an
/// entry protects; a protector ends only at a return, which ends the protectors of its frame's
/// entry and does nothing else.
pub open spec fn frames_ok(evs: Seq<TEv>, fs: Seq<Frame>) -> bool {
    &&& forall|i: int|
        0 <= i < fs.len() ==> (#[trigger] fs[i]).lo <= fs[i].ent && fs[i].ent <= fs[i].ret
            && fs[i].ret <= fs[i].hi
    &&& forall|i: int, j: int|
        0 <= i < fs.len() && 0 <= j < fs.len() && i != j ==> (#[trigger] fs[i]).hi <= (
        #[trigger] fs[j]).lo || fs[j].hi <= fs[i].lo || fbody(fs[i], fs[j]) || fbody(fs[j], fs[i])
    &&& forall|m: int|
        0 <= m < evs.len() && (#[trigger] evs[m]) is Retag && evs[m]->Retag_1.is_protected
            ==> exists|i: int| 0 <= i < fs.len() && (#[trigger] fs[i]).lo <= m < fs[i].ent
    &&& forall|m: int|
        0 <= m < evs.len() && (#[trigger] evs[m]) is EndProt && tree_ok(evs.take(m)) ==> exists|
            i: int,
        |
            0 <= i < fs.len() && (#[trigger] fs[i]).ret <= m < fs[i].hi && evs[m]->EndProt_0
                >= tree_run(evs.take(fs[i].lo as int))->Ok_0.count
    &&& forall|i: int, m: int|
        0 <= i < fs.len() && (#[trigger] fs[i]).ret <= m < fs[i].hi && m < evs.len() ==> (
        #[trigger] evs[m]) is EndProt
    &&& forall|i: int, q: nat|
        0 <= i < fs.len() && fs[i].hi < evs.len() && #[trigger] fentry_prot(evs, fs[i], q)
            ==> fends(evs, fs[i], q)
}

/// The loop heads `ls` are positions of frame `k`'s own code: after its entry, before its
/// return, and where only `k` and the frames that call it are open.
pub open spec fn fheads(fs: Seq<Frame>, k: int, ls: Seq<nat>) -> bool {
    &&& 0 <= k < fs.len()
    &&& ls.len() >= 1
    &&& fs[k].ent <= ls[0]
    &&& ls[ls.len() - 1] <= fs[k].ret
    &&& forall|i: int, j: int|
        0 <= i < ls.len() && 0 <= j < fs.len() && (#[trigger] fs[j]).lo < #[trigger] ls[i]
            && ls[i] < fs[j].hi ==> j == k || fbody(fs[j], fs[k])
}

// =============================================================================================
// Tags along a run
// =============================================================================================

/// One step of a run: the state after the first `u + 1` events.
pub proof fn lemma_run_step(evs: Seq<TEv>, u: int)
    requires
        0 <= u < evs.len(),
        tree_ok(evs.take(u + 1)),
    ensures
        tree_ok(evs.take(u)),
        ti(tree_run(evs.take(u))->Ok_0),
        tree_step(tree_run(evs.take(u))->Ok_0, evs[u]) is Ok,
        tree_run(evs.take(u + 1)) == tree_step(tree_run(evs.take(u))->Ok_0, evs[u]),
{
    let cur = evs.take(u + 1);
    assert(cur.drop_last() =~= evs.take(u));
    assert(cur.last() == evs[u]);
    lemma_tree_prefix(cur);
    lemma_ti_run(evs.take(u));
}

/// The event that created tag `q`, between the positions `b` and `l`.
pub proof fn lemma_created_at(evs: Seq<TEv>, b: int, l: int, q: nat) -> (c: int)
    requires
        0 <= b <= l <= evs.len(),
        tree_ok(evs.take(l)),
        tree_run(evs.take(b))->Ok_0.count <= q,
        q < tree_run(evs.take(l))->Ok_0.count,
    ensures
        b <= c < l,
        tree_ok(evs.take(c + 1)),
        tree_run(evs.take(c))->Ok_0.count == q,
        tree_run(evs.take(c + 1))->Ok_0.count == q + 1,
    decreases l - b,
{
    if b == l {
        assert(false);
    }
    let u = l - 1;
    lemma_run_step(evs, u);
    let a = tree_run(evs.take(u))->Ok_0;
    lemma_count_step(a, evs[u]);
    if q < a.count {
        lemma_created_at(evs, b, u, q)
    } else {
        u
    }
}

/// A tag a step creates is protected only if the step is a protected retag.
pub proof fn lemma_created_prot(a: AbsState, ev: TEv)
    requires
        ti(a),
        tree_step(a, ev) is Ok,
        tree_step(a, ev)->Ok_0.count == a.count + 1,
        tree_step(a, ev)->Ok_0.nodes[a.count].protected,
    ensures
        ev is Retag && ev->Retag_1.is_protected,
{
    hide(tree_access);
    lemma_count_step(a, ev);
    match ev {
        TEv::Retag(p, g) => {
            let rd = g.covers && !new_is_cell(g);
            let c = if rd {
                tree_access(a, p, false)->Ok_0
            } else {
                a
            };
            if rd {
                lemma_access_place(a, p, false);
            }
            assert(c.count == a.count);
            match p {
                TPtr::Tag(q) => {
                    if q < c.count {
                        lemma_add_node_ti_shape(c, Some(q), g);
                    }
                },
                TPtr::Int => {
                    if !new_is_cell(g) {
                        lemma_add_node_ti_shape(c, None, g);
                    }
                },
                TPtr::Unknown => {},
            }
        },
        _ => {},
    }
}

/// A tag unprotected at position `j` is unprotected at every later position.
pub proof fn lemma_unprot_later(evs: Seq<TEv>, j: int, m: int, x: nat)
    requires
        0 <= j <= m <= evs.len(),
        tree_ok(evs.take(m)),
        x < tree_run(evs.take(j))->Ok_0.count,
        !tree_run(evs.take(j))->Ok_0.nodes[x].protected,
    ensures
        !tree_run(evs.take(m))->Ok_0.nodes[x].protected,
{
    lemma_stays_unprotected(evs, j, m, x);
}

/// The protector end of `x` at event `j` leaves `x` unprotected at every later position.
pub proof fn lemma_ended_later(evs: Seq<TEv>, j: int, m: int, x: nat)
    requires
        0 <= j < m <= evs.len(),
        tree_ok(evs.take(m)),
        evs[j] == TEv::EndProt(x),
        x < tree_run(evs.take(j))->Ok_0.count,
    ensures
        !tree_run(evs.take(m))->Ok_0.nodes[x].protected,
{
    lemma_tree_take_ok(evs, j + 1, m);
    lemma_run_step(evs, j);
    lemma_unprotected_step(tree_run(evs.take(j))->Ok_0, evs[j], x);
    lemma_stays_unprotected(evs, j + 1, m, x);
}

/// A tag of frame `g`'s entry created at event `c` and protected at position `m`, at or after
/// `g`'s entry and before `g` returns, is protected after the entry.
pub proof fn lemma_entry_prot(evs: Seq<TEv>, g: Frame, c: int, m: int, x: nat)
    requires
        g.lo <= c < g.ent <= m <= evs.len(),
        tree_ok(evs.take(m)),
        tree_run(evs.take(c))->Ok_0.count == x,
        tree_run(evs.take(c + 1))->Ok_0.count == x + 1,
        tree_run(evs.take(m))->Ok_0.nodes[x].protected,
    ensures
        fentry_prot(evs, g, x),
{
    lemma_tree_take_ok(evs, g.ent as int, m);
    lemma_tree_take_ok(evs, c, m);
    lemma_count_grows(evs, g.lo as int, c);
    lemma_count_grows(evs, c + 1, g.ent as int);
    if !tree_run(evs.take(g.ent as int))->Ok_0.nodes[x].protected {
        lemma_unprot_later(evs, g.ent as int, m, x);
    }
}

// =============================================================================================
// L2, L4 and A5
// =============================================================================================

/// L2: no event of the loop ends the protector of a tag older than its entry.
pub proof fn lemma_frames_cl2(evs: Seq<TEv>, fs: Seq<Frame>, k: int, ls: Seq<nat>)
    requires
        frames_ok(evs, fs),
        fheads(fs, k, ls),
        ls[ls.len() - 1] <= evs.len(),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
    ensures
        cl2(evs, ls[0], ls[ls.len() - 1]),
{
    let b = ls[0];
    let l = ls[ls.len() - 1];
    let kk = evs.len() - 1;
    assert(evs.drop_last() =~= evs.take(kk));
    let f = fs[k];
    assert forall|m: int| b <= m < l && #[trigger] evs[m] is EndProt implies evs[m]->EndProt_0
        >= tree_run(evs.take(b as int))->Ok_0.count by {
        lemma_tree_take_ok(evs, m, kk);
        let i = choose|i: int|
            0 <= i < fs.len() && (#[trigger] fs[i]).ret <= m < fs[i].hi && evs[m]->EndProt_0
                >= tree_run(evs.take(fs[i].lo as int))->Ok_0.count;
        let g = fs[i];
        if g.lo < b {
            // The entry is inside `g`, so `g` is the loop's frame or calls it: either way it
            // returns after the loop.
            assert(fs[i].lo < ls[0] && ls[0] < fs[i].hi);
            assert(i == k || fbody(fs[i], fs[k]));
            assert(f.lo <= f.ent && f.ent <= f.ret && f.ret <= f.hi);
            assert(false);
        }
        lemma_tree_take_ok(evs, g.lo as int, m);
        lemma_count_grows(evs, b as int, g.lo as int);
    }
}

/// L4: at a head after the entry, the tags created since the entry are unprotected.
pub proof fn lemma_frames_cl4(evs: Seq<TEv>, fs: Seq<Frame>, k: int, ls: Seq<nat>, i: int)
    requires
        frames_ok(evs, fs),
        fheads(fs, k, ls),
        0 < i < ls.len(),
        ls[0] <= ls[i],
        ls[i] < evs.len(),
        tree_ok(evs.take(ls[i] as int)),
    ensures
        cl4(evs, ls[0], ls[i]),
{
    let b = ls[0] as int;
    let l = ls[i] as int;
    let f = fs[k];
    assert forall|q: nat|
        tree_run(evs.take(b))->Ok_0.count <= q < tree_run(evs.take(l))->Ok_0.count implies !(
        #[trigger] tree_run(evs.take(l))->Ok_0.nodes[q]).protected by {
        let c = lemma_created_at(evs, b, l, q);
        lemma_run_step(evs, c);
        let a = tree_run(evs.take(c))->Ok_0;
        if tree_run(evs.take(l))->Ok_0.nodes[q].protected {
            if !tree_run(evs.take(c + 1))->Ok_0.nodes[q].protected {
                lemma_unprot_later(evs, c + 1, l, q);
            }
            lemma_created_prot(a, evs[c]);
            let j = choose|j: int| 0 <= j < fs.len() && (#[trigger] fs[j]).lo <= c < fs[j].ent;
            let g = fs[j];
            assert(f.lo <= f.ent && g.lo <= g.ent && g.ent <= g.ret && g.ret <= g.hi);
            // `g`'s entry is in the loop, so `g` is called in the loop and has returned by the
            // head.
            if g.lo < l && l < g.hi {
                assert(fs[j].lo < ls[i] && ls[i] < fs[j].hi);
                assert(j == k || fbody(fs[j], fs[k]));
                assert(false);
            }
            assert(g.hi <= l);
            lemma_entry_prot(evs, g, c, l, q);
            assert(fends(evs, fs[j], q));
            let m = choose|m: int| g.ret <= m < g.hi && #[trigger] evs[m] == TEv::EndProt(q);
            lemma_tree_take_ok(evs, m, l);
            lemma_count_grows(evs, c + 1, m);
            lemma_ended_later(evs, m, l, q);
        }
    }
}

/// L2 and L4 together: theorems 22 and 23's `cloop`.
pub proof fn lemma_frames_cloop(evs: Seq<TEv>, fs: Seq<Frame>, k: int, ls: Seq<nat>)
    requires
        frames_ok(evs, fs),
        fheads(fs, k, ls),
        cheads(evs, ls),
        ls[ls.len() - 1] < evs.len(),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
    ensures
        cloop(evs, ls),
{
    let kk = evs.len() - 1;
    assert(evs.drop_last() =~= evs.take(kk));
    lemma_frames_cl2(evs, fs, k, ls);
    assert forall|i: int| 0 < i < ls.len() implies cl4(evs, ls[0], #[trigger] ls[i]) by {
        assert(ls[0] < ls[i]);
        assert(ls[i] <= ls[ls.len() - 1]) by {
            if i < ls.len() - 1 {
                assert(ls[i] < ls[ls.len() - 1]);
            }
        }
        lemma_tree_take_ok(evs, ls[i] as int, kk);
        lemma_frames_cl4(evs, fs, k, ls, i);
    }
}

/// A5: the protector ends of a return end, before the next event that is not one, every tag
/// protected at them and newer than the first.
pub proof fn lemma_frames_a5(evs: Seq<TEv>, fs: Seq<Frame>)
    requires
        frames_ok(evs, fs),
    ensures
        a5_frames(evs),
{
    assert forall|i: int, x: nat, m: int|
        #![trigger prot_at(evs, i, x), evs[m]]
        0 <= i < m < evs.len() && evs[i] is EndProt && !(evs[m] is EndProt) && evs[i]->EndProt_0
            < x && prot_at(evs, i, x) implies exists|j: int|
        i < j < m && #[trigger] evs[j] == TEv::EndProt(x) by {
        lemma_frames_a5_at(evs, fs, i, x, m);
    }
}

/// A5 at one protector end `i`, one tag `x` and one later event `m`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_frames_a5_at(evs: Seq<TEv>, fs: Seq<Frame>, i: int, x: nat, m: int)
    requires
        frames_ok(evs, fs),
        0 <= i < m < evs.len(),
        evs[i] is EndProt,
        !(evs[m] is EndProt),
        evs[i]->EndProt_0 < x,
        prot_at(evs, i, x),
    ensures
        exists|j: int| i < j < m && #[trigger] evs[j] == TEv::EndProt(x),
{
    let t = evs[i]->EndProt_0;
    // The return that ends `t`.
    let ig = choose|ig: int|
        0 <= ig < fs.len() && (#[trigger] fs[ig]).ret <= i < fs[ig].hi && evs[i]->EndProt_0
            >= tree_run(evs.take(fs[ig].lo as int))->Ok_0.count;
    let g = fs[ig];
    assert(g.lo <= g.ent && g.ent <= g.ret && g.ret <= g.hi);
    // The return goes on until `m` at least.
    if m < g.hi {
        assert(evs[m] is EndProt);
    }
    assert(g.hi <= m);
    // The event that created `x`, after `g` was called.
    lemma_tree_take_ok(evs, g.lo as int, i);
    let c = lemma_created_at(evs, g.lo as int, i, x);
    lemma_run_step(evs, c);
    if !tree_run(evs.take(c + 1))->Ok_0.nodes[x].protected {
        lemma_unprot_later(evs, c + 1, i, x);
    }
    lemma_created_prot(tree_run(evs.take(c))->Ok_0, evs[c]);
    if c < g.ent {
        // `x` is a tag of `g`'s entry: `g`'s return ends it, after `i`.
        lemma_entry_prot(evs, g, c, i, x);
        assert(fends(evs, fs[ig], x));
        let j = choose|j: int| g.ret <= j < g.hi && #[trigger] evs[j] == TEv::EndProt(x);
        if j < i {
            lemma_tree_take_ok(evs, j, i);
            lemma_count_grows(evs, c + 1, j);
            lemma_ended_later(evs, j, i, x);
        }
        assert(j != i);
        assert(i < j < m && evs[j] == TEv::EndProt(x));
    } else {
        // `x` is a tag of the entry of a call `g` makes, which has returned by `i`.
        if c >= g.ret {
            assert(evs[c] is EndProt);
        }
        let ih = choose|ih: int| 0 <= ih < fs.len() && (#[trigger] fs[ih]).lo <= c < fs[ih].ent;
        let h = fs[ih];
        assert(ih != ig);
        assert(h.lo <= h.ent && h.ent <= h.ret && h.ret <= h.hi);
        assert(fbody(fs[ig], fs[ih]));
        lemma_entry_prot(evs, h, c, i, x);
        assert(fends(evs, fs[ih], x));
        let j = choose|j: int| h.ret <= j < h.hi && #[trigger] evs[j] == TEv::EndProt(x);
        lemma_tree_take_ok(evs, j, i);
        lemma_count_grows(evs, c + 1, j);
        lemma_ended_later(evs, j, i, x);
        assert(false);
    }
}

// =============================================================================================
// An example: the frame model holds of a run with a call
// =============================================================================================

/// A mutable reference argument, protected, whose range does not cover the location.
pub open spec fn fex_retag() -> Retag {
    Retag {
        covers: false,
        in_cell: false,
        freeze: true,
        is_shared: false,
        is_protected: true,
        is_strong: true,
    }
}

/// A call whose entry retags its argument from the root (tag 1, protected), whose return ends
/// that protector, and an access in the caller after it.
pub open spec fn fex_evs() -> Seq<TEv> {
    seq![TEv::Retag(TPtr::Tag(0), fex_retag()), TEv::EndProt(1), TEv::Access(TPtr::Tag(0), false)]
}

pub open spec fn fex_frames() -> Seq<Frame> {
    seq![Frame { lo: 0, ent: 1, ret: 1, hi: 2 }]
}

/// The frame model is not vacuous: the example's run, with a protector created at a call's entry
/// and ended at its return, has frames.
pub proof fn lemma_frames_example()
    ensures
        frames_ok(fex_evs(), fex_frames()),
        fex_evs()[0] is Retag && fex_evs()[0]->Retag_1.is_protected,
        fex_evs()[1] == TEv::EndProt(1),
{
    let evs = fex_evs();
    let fs = fex_frames();
    let g = fex_retag();
    let e0 = evs.take(0);
    let e1 = evs.take(1);
    assert(e0 =~= Seq::<TEv>::empty());
    assert(e1.drop_last() =~= Seq::<TEv>::empty());
    assert(e1.last() == evs[0]);
    let a0 = tree_init();
    assert(tree_run(e0) == Out::Ok(a0));
    let a1 = tree_new_tag(a0, TPtr::Tag(0), g);
    assert(!new_is_cell(g));
    assert(tree_run(e1) == Out::Ok(a1));
    lemma_add_node_ti_shape(a0, Some(0nat), g);
    assert(a1.count == 2 && a1.nodes[1].protected);
    let f = fs[0];
    assert(f == Frame { lo: 0, ent: 1, ret: 1, hi: 2 });
    assert forall|m: int|
        0 <= m < evs.len() && (#[trigger] evs[m]) is Retag && evs[m]->Retag_1.is_protected
            implies exists|i: int| 0 <= i < fs.len() && (#[trigger] fs[i]).lo <= m < fs[i].ent by {
        assert(m == 0);
        assert(fs[0].lo <= m < fs[0].ent);
    }
    assert forall|m: int|
        0 <= m < evs.len() && (#[trigger] evs[m]) is EndProt && tree_ok(evs.take(m)) implies exists|
            i: int,
        |
            0 <= i < fs.len() && (#[trigger] fs[i]).ret <= m < fs[i].hi && evs[m]->EndProt_0
                >= tree_run(evs.take(fs[i].lo as int))->Ok_0.count by {
        assert(m == 1);
        assert(fs[0].ret <= m < fs[0].hi && evs[m]->EndProt_0 >= tree_run(evs.take(
            fs[0].lo as int))->Ok_0.count);
    }
    assert forall|i: int, m: int|
        0 <= i < fs.len() && (#[trigger] fs[i]).ret <= m < fs[i].hi && m < evs.len() implies (
        #[trigger] evs[m]) is EndProt by {
        assert(i == 0 && m == 1);
    }
    assert forall|i: int, q: nat|
        0 <= i < fs.len() && fs[i].hi < evs.len() && #[trigger] fentry_prot(evs, fs[i], q)
            implies fends(evs, fs[i], q) by {
        assert(i == 0);
        assert(q == 1);
        assert(fs[0].ret <= 1 < fs[0].hi && evs[1] == TEv::EndProt(q));
    }
}

// =============================================================================================
// The theorems with the frame model
// =============================================================================================

/// Theorem 18 with the frame model in place of A5.
pub proof fn theorem_kno_false_alarm_frames(ch: spec_fn(nat) -> u8, evs: Seq<TEv>,
    tr: Seq<XDrv>, codes: Seq<u8>, k: nat, fs: Seq<Frame>)
    requires
        xtrace(ch, evs, tr, codes),
        frames_ok(evs, fs),
        k < evs.len(),
        tree_ok(evs.take((k + 1) as int)),
        forall|m: int| 0 <= m < k ==> #[trigger] codes[m] == WATCHED_OK,
    ensures
        codes[k as int] == WATCHED_OK || kgiveup(codes[k as int]),
{
    lemma_frames_a5(evs, fs);
    theorem_kno_false_alarm(ch, evs, tr, codes, k);
}

/// Theorem 19 with the frame model in place of A5.
pub proof fn theorem_kcomplete_frames(evs: Seq<TEv>, d0: XDrv, fs: Seq<Frame>)
    requires
        xinit(d0),
        frames_ok(evs, fs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
    ensures
        exists|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
            #[trigger] xreport(ch, evs, tr, codes, m, d0),
{
    lemma_frames_a5(evs, fs);
    theorem_kcomplete(evs, d0);
}

/// Theorem 20 with the frame model in place of A5.
pub proof fn theorem_kcomplete_noexp_frames(evs: Seq<TEv>, d0: XDrv, fs: Seq<Frame>)
    requires
        xinit(d0),
        no_int(evs),
        frames_ok(evs, fs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
    ensures
        exists|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
            #[trigger] xreport_noexp(ch, evs, tr, codes, m, d0),
{
    lemma_frames_a5(evs, fs);
    theorem_kcomplete_noexp(evs, d0);
}

/// Theorem 22 with the frame model in place of A5, L2 and L4: the loop's heads are in the code
/// of frame `k` (before the run's last event).
pub proof fn theorem_kcontract_frames(evs: Seq<TEv>, d0: XDrv, fs: Seq<Frame>, k: int,
    ls: Seq<nat>, common: u8, writers: u8, may: u8, inits: u8)
    requires
        xinit(d0),
        d0.s.expose_slots == 0,
        no_int(evs),
        frames_ok(evs, fs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
        cheads(evs, ls),
        ls[ls.len() - 1] < evs.len(),
        fheads(fs, k, ls),
    ensures
        exists|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
            #[trigger] xreport(ch, evs, tr, codes, m, d0) && ccaught(ch, evs, tr, m, ls, common,
                writers, may, inits),
{
    lemma_frames_a5(evs, fs);
    lemma_frames_cloop(evs, fs, k, ls);
    theorem_kcontract(evs, d0, ls, common, writers, may, inits);
}

/// Theorem 23 with the frame model in place of A5, L2 and L4: the loop's heads are in the code
/// of frame `k` (before the run's last event).
pub proof fn theorem_kcontract6_frames(evs: Seq<TEv>, d0: XDrv, fs: Seq<Frame>, k: int,
    ls: Seq<nat>, us: Seq<(nat, bool)>, common: u8, writers: u8, may: u8, inits: u8)
    requires
        xinit(d0),
        no_int(evs),
        frames_ok(evs, fs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
        cheads(evs, ls),
        ls[ls.len() - 1] < evs.len(),
        fheads(fs, k, ls),
        forall|q: int| 0 <= q < us.len() ==> (#[trigger] us[q]).0 < tree_run(evs.take(
            ls[0] as int))->Ok_0.count,
    ensures
        ccaught6(evs, d0, ls, us, common, writers, may, inits),
{
    lemma_frames_a5(evs, fs);
    lemma_frames_cloop(evs, fs, k, ls);
    theorem_kcontract6(evs, d0, ls, us, common, writers, may, inits);
}

} // verus!
