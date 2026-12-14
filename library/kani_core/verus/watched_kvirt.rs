// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The virtual run of a loop's contract check with exposure slots: the run of events in which
//! the exposures the contract run cannot see are replaced by no event (a protector end of no
//! tag). Without pointers created from integers, its tree is the real run's tree but for
//! exposure flags (`tsim`, `lemma_tsim_run`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{
    WatchedSlot, check_fn, step_fn, fill_fn, cand_fn, unprotect_fn, slot_empty_fn, WATCHED_OK,
    WATCHED_EXPOSED_TAG, WATCHED_UNKNOWN_TAG, WATCHED_OTHER_TAG, WATCHED_UNKNOWN,
};
use crate::watched_compose::{slot_perm, slot_node, slot_ok, no_int, no_int_ev, lemma_slot_none};
use crate::watched_wild::*;
use crate::watched_kspec::*;
use crate::watched_kwild::*;
use crate::watched_kperm::*;
use crate::watched_kinst::*;
use crate::watched_knoexp::*;

verus! {

// =============================================================================================
// Trees equal but for exposures
// =============================================================================================

/// Two nodes equal but for their exposure.
pub open spec fn nsim(m: Node, n: Node) -> bool {
    &&& m.ancestors == n.ancestors && m.main == n.main && m.perm == n.perm
    &&& m.protected == n.protected && m.strong == n.strong && m.initialized == n.initialized
    &&& m.cell == n.cell && m.alias == n.alias && m.stored == n.stored
}

/// Two trees equal but for exposures.
pub open spec fn tsim(a: AbsState, b: AbsState) -> bool {
    &&& a.count == b.count
    &&& forall|t: nat| t < a.count ==> #[trigger] nsim(a.nodes[t], b.nodes[t])
}

pub proof fn lemma_nsim_local(m: Node, n: Node, wr: bool)
    requires
        nsim(m, n),
    ensures
        (local_step(m, wr) is Some) == (local_step(n, wr) is Some),
        local_step(m, wr) is Some ==> nsim(local_step(m, wr)->Some_0, local_step(n, wr)->Some_0),
{
}

pub proof fn lemma_nsim_foreign(m: Node, n: Node, wr: bool)
    requires
        nsim(m, n),
    ensures
        (foreign_step(m, wr) is Some) == (foreign_step(n, wr) is Some),
        foreign_step(m, wr) is Some ==> nsim(foreign_step(m, wr)->Some_0, foreign_step(n,
            wr)->Some_0),
{
}

/// An access with the same sets of local and foreign tags.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_tsim_apply(a: AbsState, b: AbsState, l: ISet<nat>, f: ISet<nat>, wr: bool)
    requires
        tsim(a, b),
    ensures
        (tapply(a, l, f, wr) is Some) == (tapply(b, l, f, wr) is Some),
        tapply(a, l, f, wr) is Some ==> tsim(tapply(a, l, f, wr)->Some_0, tapply(b, l, f,
            wr)->Some_0),
{
    hide(local_step);
    hide(foreign_step);
    lemma_tapply(a, l, f, wr);
    lemma_tapply(b, l, f, wr);
    assert forall|t: nat| t < a.count implies (#[trigger] apply_step(a, l, f, t, wr) is Some) == (
        apply_step(b, l, f, t, wr) is Some) && (apply_step(a, l, f, t, wr) is Some ==> nsim(
        apply_step(a, l, f, t, wr)->Some_0, apply_step(b, l, f, t, wr)->Some_0)) by {
        assert(nsim(a.nodes[t], b.nodes[t]));
        lemma_nsim_local(a.nodes[t], b.nodes[t], wr);
        lemma_nsim_foreign(a.nodes[t], b.nodes[t], wr);
    }
    if tapply(a, l, f, wr) is Some {
        assert(forall|t: nat| t < b.count ==> #[trigger] apply_step(b, l, f, t, wr) is Some) by {
            assert forall|t: nat| t < b.count implies #[trigger] apply_step(b, l, f, t, wr) is Some by {
                assert(apply_step(a, l, f, t, wr) is Some);
            }
        }
        let a2 = tapply(a, l, f, wr)->Some_0;
        let b2 = tapply(b, l, f, wr)->Some_0;
        assert forall|t: nat| t < a2.count implies #[trigger] nsim(a2.nodes[t], b2.nodes[t]) by {
            assert(a2.nodes[t] == apply_step(a, l, f, t, wr)->Some_0);
            assert(b2.nodes[t] == apply_step(b, l, f, t, wr)->Some_0);
        }
    } else {
        if tapply(b, l, f, wr) is Some {
            assert forall|t: nat| t < a.count implies #[trigger] apply_step(a, l, f, t, wr) is Some by {
                assert(apply_step(b, l, f, t, wr) is Some);
            }
        }
    }
}

/// The local and foreign tags of an access through `e`.
pub proof fn lemma_tsim_sets(a: AbsState, b: AbsState, e: nat)
    requires
        tsim(a, b),
        e < a.count,
    ensures
        local_set(a, e) =~= local_set(b, e),
        foreign_set(a, e) =~= foreign_set(b, e),
{
    assert(nsim(a.nodes[e], b.nodes[e]));
    assert forall|t: nat| #[trigger] local_set(a, e).contains(t) == local_set(b, e).contains(t) by {
        if t < a.count {
            assert(nsim(a.nodes[t], b.nodes[t]));
        }
    }
    assert forall|t: nat| #[trigger] foreign_set(a, e).contains(t) == foreign_set(b, e).contains(t)
        by {
        if t < a.count {
            assert(nsim(a.nodes[t], b.nodes[t]));
        }
    }
}

/// The tags a protector end treats as foreign, in the allocation's tree alone.
pub proof fn lemma_tsim_end_foreign(a: AbsState, b: AbsState, p: nat)
    requires
        tsim(a, b),
        p < a.count,
        all_main(a),
        all_main(b),
    ensures
        end_foreign(a, p) =~= end_foreign(b, p),
{
    reveal(end_foreign);
    assert(nsim(a.nodes[p], b.nodes[p]));
    assert forall|t: nat| #[trigger] end_foreign(a, p).contains(t) == end_foreign(b, p).contains(t)
        by {
        if t < a.count {
            assert(nsim(a.nodes[t], b.nodes[t]));
            assert(a.nodes[t].main && b.nodes[t].main);
            assert(!end_skipped(a, p, t) && !end_skipped(b, p, t));
            assert(desc_of(a, p, t) == desc_of(b, p, t));
        }
    }
}

/// An access through a pointer that is not created from an integer.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_tsim_access(a: AbsState, b: AbsState, p: TPtr, wr: bool)
    requires
        tsim(a, b),
        ti(a),
        all_main(a),
        all_main(b),
        !(p is Int),
    ensures
        (tree_access(a, p, wr) is Ok) == (tree_access(b, p, wr) is Ok),
        tree_access(a, p, wr) is Ok ==> tsim(tree_access(a, p, wr)->Ok_0, tree_access(b, p,
            wr)->Ok_0),
{

    match p {
        TPtr::Tag(e) => {
            if e < a.count {
                assert(nsim(a.nodes[e], b.nodes[e]));
                let x = eff(a, e);
                assert(eff(b, e) == x);
                assert(x < a.count) by {
                    if a.nodes[e].cell {
                        reveal(ti);
                        assert(cell_ok(a, e));
                    }
                }
                assert(a.nodes[x].main && b.nodes[x].main);
                lemma_tsim_sets(a, b, x);
                lemma_tsim_apply(a, b, local_set(a, x), foreign_set(a, x), wr);
            }
        },
        _ => {},
    }
}

/// A protector end.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_tsim_end(a: AbsState, b: AbsState, t: nat)
    requires
        tsim(a, b),
        all_main(a),
        all_main(b),
    ensures
        (tree_end(a, t) is Ok) == (tree_end(b, t) is Ok),
        tree_end(a, t) is Ok ==> tsim(tree_end(a, t)->Ok_0, tree_end(b, t)->Ok_0),
{
    if t < a.count {
        assert(nsim(a.nodes[t], b.nodes[t]));
        if end_cond(a.nodes[t]) {
            assert(a.nodes[t].main);
            lemma_tsim_sets(a, b, t);
            lemma_tsim_end_foreign(a, b, t);
            let wr = a.nodes[t].perm == Perm::Active;
            lemma_tsim_apply(a, b, local_set(a, t), end_foreign(a, t), wr);
            if tapply(a, local_set(a, t), end_foreign(a, t), wr) is Some {
                let a2 = tapply(a, local_set(a, t), end_foreign(a, t), wr)->Some_0;
                let b2 = tapply(b, local_set(b, t), end_foreign(b, t), wr)->Some_0;
                lemma_tapply(a, local_set(a, t), end_foreign(a, t), wr);
                lemma_tapply(b, local_set(b, t), end_foreign(b, t), wr);
                assert(nsim(a2.nodes[t], b2.nodes[t]));
                let a3 = set_node(a2, t, unprotect(a2.nodes[t]));
                let b3 = set_node(b2, t, unprotect(b2.nodes[t]));
                assert forall|u: nat| u < a3.count implies #[trigger] nsim(a3.nodes[u], b3.nodes[u]) by {
                    assert(nsim(a2.nodes[u], b2.nodes[u]));
                }
            }
        } else {
            let a3 = set_node(a, t, unprotect(a.nodes[t]));
            let b3 = set_node(b, t, unprotect(b.nodes[t]));
            assert forall|u: nat| u < a3.count implies #[trigger] nsim(a3.nodes[u], b3.nodes[u]) by {
                assert(nsim(a.nodes[u], b.nodes[u]));
            }
        }
    }
}

/// The retag's new tag.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_tsim_new_tag(a: AbsState, b: AbsState, p: TPtr, g: Retag)
    requires
        tsim(a, b),
        !(p is Int),
    ensures
        tsim(tree_new_tag(a, p, g), tree_new_tag(b, p, g)),
{
    match p {
        TPtr::Tag(q) => {
            if q < a.count {
                assert(nsim(a.nodes[q], b.nodes[q]));
                let na = new_node(a, Some(q), a.count, g);
                let nb = new_node(b, Some(q), b.count, g);
                assert(nsim(na, nb));
                let a2 = add_node(a, na);
                let b2 = add_node(b, nb);
                assert forall|u: nat| u < a2.count implies #[trigger] nsim(a2.nodes[u], b2.nodes[u]) by {
                    if u < a.count {
                        assert(nsim(a.nodes[u], b.nodes[u]));
                    }
                }
            }
        },
        _ => {},
    }
}

/// An event that is not an exposure, without a pointer created from an integer.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_tsim_step(a: AbsState, b: AbsState, ev: TEv)
    requires
        tsim(a, b),
        ti(a),
        ti(b),
        all_main(a),
        all_main(b),
        no_int_ev(ev),
        !(ev is Expose),
    ensures
        (tree_step(a, ev) is Ok) == (tree_step(b, ev) is Ok),
        tree_step(a, ev) is Ok ==> tsim(tree_step(a, ev)->Ok_0, tree_step(b, ev)->Ok_0),
{
    hide(tree_access);
    hide(tree_end);
    hide(tree_new_tag);
    match ev {
        TEv::Access(p, wr) => lemma_tsim_access(a, b, p, wr),
        TEv::Dealloc(p) => {
            lemma_tsim_access(a, b, p, true);
            if tree_access(a, p, true) is Ok {
                let ma = tree_access(a, p, true)->Ok_0;
                let mb = tree_access(b, p, true)->Ok_0;
                assert(strong_ub(ma) == strong_ub(mb)) by {
                    if strong_ub(ma) {
                        let t = choose|t: nat| t < ma.count && {
                            let n = #[trigger] ma.nodes[t];
                            n.protected && n.strong && n.initialized && !n.cell
                        };
                        assert(nsim(ma.nodes[t], mb.nodes[t]));
                    }
                    if strong_ub(mb) {
                        let t = choose|t: nat| t < mb.count && {
                            let n = #[trigger] mb.nodes[t];
                            n.protected && n.strong && n.initialized && !n.cell
                        };
                        assert(nsim(ma.nodes[t], mb.nodes[t]));
                    }
                }
            }
        },
        TEv::EndProt(t) => lemma_tsim_end(a, b, t),
        TEv::Retag(p, g) => {
            let rd = g.covers && !new_is_cell(g);
            if rd {
                lemma_tsim_access(a, b, p, false);
                if tree_access(a, p, false) is Ok {
                    lemma_tsim_new_tag(tree_access(a, p, false)->Ok_0, tree_access(b, p,
                        false)->Ok_0, p, g);
                }
            } else {
                lemma_tsim_new_tag(a, b, p, g);
            }
        },
        TEv::Expose(_) => {},
    }
}

/// An exposure in one run and none in the other.
pub proof fn lemma_tsim_expose(a: AbsState, b: AbsState, p: TPtr)
    requires
        tsim(a, b),
        ti(a),
    ensures
        tree_step(a, TEv::Expose(p)) is Ok,
        tsim(tree_step(a, TEv::Expose(p))->Ok_0, b),
{
    match p {
        TPtr::Tag(e) => {
            if e < a.count {
                // The exposure marks the pointer's own tag (a `Cell`'s too).
                let x = e;
                let a2 = set_node(a, x, Node { exposed: true, ..a.nodes[x] });
                assert forall|u: nat| u < a2.count implies #[trigger] nsim(a2.nodes[u], b.nodes[u]) by {
                    assert(nsim(a.nodes[u], b.nodes[u]));
                }
            }
        },
        _ => {},
    }
}

/// The same exposure in both runs.
pub proof fn lemma_tsim_expose2(a: AbsState, b: AbsState, p: TPtr)
    requires
        tsim(a, b),
        ti(a),
        ti(b),
    ensures
        tree_step(a, TEv::Expose(p)) is Ok,
        tree_step(b, TEv::Expose(p)) is Ok,
        tsim(tree_step(a, TEv::Expose(p))->Ok_0, tree_step(b, TEv::Expose(p))->Ok_0),
{
    lemma_tsim_expose(a, b, p);
    let a2 = tree_step(a, TEv::Expose(p))->Ok_0;
    assert(tsim(b, a2)) by {
        assert forall|u: nat| u < b.count implies #[trigger] nsim(b.nodes[u], a2.nodes[u]) by {
            assert(nsim(a2.nodes[u], b.nodes[u]));
        }
    }
    lemma_tsim_expose(b, a2, p);
    let b2 = tree_step(b, TEv::Expose(p))->Ok_0;
    assert forall|u: nat| u < a2.count implies #[trigger] nsim(a2.nodes[u], b2.nodes[u]) by {
        assert(nsim(b2.nodes[u], a2.nodes[u]));
    }
}

/// No event: the end of the protector of a tag that does not exist.
pub proof fn lemma_tree_noop(a: AbsState, n: nat)
    requires
        a.count <= n,
    ensures
        tree_step(a, TEv::EndProt(n)) == Out::Ok(a),
{
}

// =============================================================================================
// The virtual run
// =============================================================================================

/// The virtual events: `evs` with the exposures not kept (`keep`) replaced by the end of the
/// protector of no tag (`n`, more than the number of tags).
pub open spec fn cvirt(evs: Seq<TEv>, keep: spec_fn(int) -> bool, n: nat) -> Seq<TEv> {
    Seq::new(
        evs.len(),
        |t: int|
            if evs[t] is Expose && !keep(t) {
                TEv::EndProt(n)
            } else {
                evs[t]
            },
    )
}

pub proof fn lemma_tsim_sym(a: AbsState, b: AbsState)
    requires
        tsim(a, b),
    ensures
        tsim(b, a),
{
    assert forall|t: nat| t < b.count implies #[trigger] nsim(b.nodes[t], a.nodes[t]) by {
        assert(nsim(a.nodes[t], b.nodes[t]));
    }
}

pub proof fn lemma_tsim_refl(a: AbsState)
    ensures
        tsim(a, a),
{
    assert forall|t: nat| t < a.count implies #[trigger] nsim(a.nodes[t], a.nodes[t]) by {}
}

/// At most one tag per event.
pub proof fn lemma_count_bound(evs: Seq<TEv>)
    requires
        tree_ok(evs),
    ensures
        tree_run(evs)->Ok_0.count <= evs.len() + 1,
    decreases evs.len(),
{
    if evs.len() > 0 {
        lemma_tree_prefix(evs);
        lemma_count_bound(evs.drop_last());
        lemma_ti_run(evs.drop_last());
        lemma_count_step(tree_run(evs.drop_last())->Ok_0, evs.last());
    }
}

/// The prefixes keep no pointer created from an integer.
pub proof fn lemma_no_int_take(evs: Seq<TEv>, t: int)
    requires
        no_int(evs),
        0 <= t <= evs.len(),
    ensures
        no_int(evs.take(t)),
{
    assert forall|i: int| 0 <= i < evs.take(t).len() implies #[trigger] no_int_ev(evs.take(t)[i])
        by {
        assert(evs.take(t)[i] == evs[i]);
    }
}

/// The virtual run has no pointer created from an integer either.
pub proof fn lemma_cvirt_no_int(evs: Seq<TEv>, keep: spec_fn(int) -> bool, n: nat)
    requires
        no_int(evs),
    ensures
        no_int(cvirt(evs, keep, n)),
{
    let v = cvirt(evs, keep, n);
    assert forall|i: int| 0 <= i < v.len() implies #[trigger] no_int_ev(v[i]) by {
        assert(no_int_ev(evs[i]));
    }
}

/// The trees of the virtual run and of the run are equal but for exposures.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_tsim_run(evs: Seq<TEv>, keep: spec_fn(int) -> bool, n: nat, t: int)
    requires
        no_int(evs),
        n > evs.len(),
        0 <= t <= evs.len(),
    ensures
        tree_ok(cvirt(evs, keep, n).take(t)) == tree_ok(evs.take(t)),
        tree_ok(evs.take(t)) ==> tsim(tree_run(cvirt(evs, keep, n).take(t))->Ok_0, tree_run(
            evs.take(t))->Ok_0),
    decreases t,
{
    hide(tree_step);
    let v = cvirt(evs, keep, n);
    if t == 0 {
        assert(v.take(0) =~= Seq::<TEv>::empty());
        assert(evs.take(0) =~= Seq::<TEv>::empty());
        lemma_tsim_refl(tree_init());
    } else {
        let u = t - 1;
        lemma_tsim_run(evs, keep, n, u);
        let cv = v.take(t);
        let ce = evs.take(t);
        assert(cv.drop_last() =~= v.take(u));
        assert(ce.drop_last() =~= evs.take(u));
        assert(cv.last() == v[u]);
        assert(ce.last() == evs[u]);
        if tree_ok(evs.take(u)) {
            let a = tree_run(v.take(u))->Ok_0;
            let b = tree_run(evs.take(u))->Ok_0;
            lemma_cvirt_no_int(evs, keep, n);
            lemma_no_int_take(v, u);
            lemma_no_int_take(evs, u);
            lemma_ti_run(v.take(u));
            lemma_ti_run(evs.take(u));
            lemma_noint_main(v.take(u));
            lemma_noint_main(evs.take(u));
            assert(no_int_ev(evs[u]));
            if evs[u] is Expose && !keep(u) {
                assert(v[u] == TEv::EndProt(n));
                lemma_count_bound(v.take(u));
                lemma_tree_noop(a, n);
                lemma_tsim_sym(a, b);
                lemma_tsim_expose(b, a, evs[u]->Expose_0);
                lemma_tsim_sym(tree_step(b, evs[u])->Ok_0, a);
            } else {
                assert(v[u] == evs[u]);
                if evs[u] is Expose {
                    lemma_tsim_expose2(a, b, evs[u]->Expose_0);
                } else {
                    lemma_tsim_step(a, b, evs[u]);
                }
            }
        }
    }
}

} // verus!
