// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Footprint stubs are sound: the theorem that lets Kani rely on `#[kani::stub_verified]` for a
//! function with a `#[kani::footprint]`.
//!
//! Conditions used across the proof's files:
//! - the stub's gate checks that every argument into the tracked object has a tag the checks
//!   know (`Stmt::Check`);
//! - at memory the body allocates, no slot is filled where the call starts.
//! Part 1 is the order on nodes that the proof of a footprint checks at its end (`dom`, the
//! UB-dominance order: every sequence of events that is undefined behavior from the old node is
//! undefined behavior from the new one; `watched_dom_slots` computes it), and why it is a
//! simulation. Part 2 is the watched-tag monitor restricted to its slots `W` and `T` with both
//! slots checked (an instance of the monitor, as the footprint runtime sees it), and programs over
//! pointer variables. Later parts state the proof's obligations and the theorem.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;

verus! {

// =============================================================================================
// Part 1. The order on nodes
// =============================================================================================

/// `a` is at or below `b`: every sequence of events that is undefined behavior from `b` is
/// undefined behavior from `a`, so a state whose nodes are all at or below another's reports
/// every violation the other one reports. It is the tree crate's `loop_le` on the permission and
/// the protector, with the initialized flag compared only under a protector, plus two conditions
/// for protected nodes: Frozen only from Frozen, and an initialized node that is not Disabled is
/// not Disabled. The initialized flag of an unprotected node is not compared: the transitions
/// read it only under a protector, and none makes an unprotected node protected, so the two
/// states of such a node lead to the same results (`lemma_dom_unprotected_init`,
/// `lemma_unprotected_stays`, and the simulation lemmas below). The end check Kani runs
/// (`watched_dom_slots`) computes the stronger `dom_check`, which also requires a node that
/// becomes Frozen to be initialized. Under a protector a node becomes Frozen only from Frozen, so
/// that condition constrains only the initialized flag of an unprotected node; `dom` leaves it
/// out, which keeps it transitive (`lemma_dom_trans`).
pub open spec fn dom(a: WNode, b: WNode) -> bool {
    &&& perm_le(a.perm, b.perm)
    &&& (b.perm matches Perm::Reserved { conflicted: true, .. }) ==> (a.perm == b.perm || a.perm
        == Perm::Disabled)
    &&& (b.protected && b.initialized) ==> a.initialized
    &&& a.protected == b.protected
    &&& a.strong == b.strong
    &&& a.cell == b.cell
    &&& (b.protected && a.perm == Perm::Frozen) ==> b.perm == Perm::Frozen
    &&& (b.protected && b.initialized && b.perm != Perm::Disabled) ==> a.perm != Perm::Disabled
}

/// The order the end check Kani runs computes (`watched_dom_slots`): `dom`, and a node that
/// becomes Frozen is initialized. It is stronger than `dom`; without a protector, the extra
/// condition is on an initialized flag no transition reads.
pub open spec fn dom_check(a: WNode, b: WNode) -> bool {
    &&& dom(a, b)
    &&& (a.perm == Perm::Frozen && b.perm != Perm::Frozen) ==> a.initialized
}

/// A node a slot can hold: Miri's invariants (`wn_ok`), and not a `Cell` (a slot never holds a
/// `Cell` tag: `watched_new_borrow` fills no slot for one).
pub open spec fn sn_ok(n: WNode) -> bool {
    wn_ok(n) && !n.cell
}

pub proof fn lemma_dom_refl(a: WNode)
    requires sn_ok(a),
    ensures dom(a, a),
{
}

pub proof fn lemma_dom_trans(a: WNode, b: WNode, c: WNode)
    requires dom(a, b), dom(b, c), sn_ok(a), sn_ok(b), sn_ok(c),
    ensures dom(a, c),
{
}

/// The two states of an unprotected node, initialized or not, are each at or below the other: by
/// the simulation lemmas below, every sequence of events gives both the same verdicts.
pub proof fn lemma_dom_unprotected_init(a: WNode, b: WNode)
    requires
        sn_ok(a),
        sn_ok(b),
        !a.protected,
        a.perm == b.perm,
        a.protected == b.protected,
        a.strong == b.strong,
        a.cell == b.cell,
    ensures
        dom(a, b),
        dom(b, a),
{
}

/// No transition makes an unprotected node protected: a protector's end only clears it, and an
/// access keeps it.
pub proof fn lemma_unprotected_stays(n: WNode, wr: bool)
    requires
        !n.protected,
    ensures
        w_local(n, wr) is Some ==> !w_local(n, wr)->Some_0.protected,
        w_foreign(n, wr) is Some ==> !w_foreign(n, wr)->Some_0.protected,
        !w_unprotect(n).protected,
{
}

/// A local access: if `b` rejects it, `a` does; if both take it, the order is kept.
pub proof fn lemma_dom_local(a: WNode, b: WNode, wr: bool)
    requires dom(a, b), sn_ok(a), sn_ok(b),
    ensures
        w_local(b, wr) is None ==> w_local(a, wr) is None,
        (w_local(a, wr) is Some && w_local(b, wr) is Some) ==> dom(w_local(a, wr)->Some_0,
            w_local(b, wr)->Some_0),
{
}

/// A foreign access: if `b` rejects it, `a` does; if both take it, the order is kept.
pub proof fn lemma_dom_foreign(a: WNode, b: WNode, wr: bool)
    requires dom(a, b), sn_ok(a), sn_ok(b),
    ensures
        w_foreign(b, wr) is None ==> w_foreign(a, wr) is None,
        (w_foreign(a, wr) is Some && w_foreign(b, wr) is Some) ==> dom(w_foreign(a, wr)->Some_0,
            w_foreign(b, wr)->Some_0),
{
}

pub proof fn lemma_dom_unprotect(a: WNode, b: WNode)
    requires dom(a, b), sn_ok(a), sn_ok(b),
    ensures dom(w_unprotect(a), w_unprotect(b)),
{
}

/// An extra foreign access lowers a node (or is rejected).
pub proof fn lemma_foreign_lowers(a: WNode, wr: bool)
    requires sn_ok(a), w_foreign(a, wr) is Some,
    ensures dom(w_foreign(a, wr)->Some_0, a),
{
}

/// A foreign write leaves a node at or below where a foreign read leaves a node above it.
pub proof fn lemma_write_below_read(a: WNode, b: WNode)
    requires dom(a, b), sn_ok(a), sn_ok(b), w_foreign(a, true) is Some, w_foreign(b, false) is Some,
    ensures dom(w_foreign(a, true)->Some_0, w_foreign(b, false)->Some_0),
{
}

/// The protector end access of a slot's tag: it happens (`end_cond`) and is a write (Active).
pub open spec fn s_end(n: WNode) -> bool {
    n.protected && n.initialized && n.perm != Perm::Disabled && !n.cell
}

pub open spec fn s_end_write(n: WNode) -> bool {
    n.perm == Perm::Active
}

/// A protector end access from a node at or below another is at least as strong: it happens if
/// the other's does, and is a write if the other's is.
pub proof fn lemma_end_kind_dom(a: WNode, b: WNode)
    requires dom(a, b), sn_ok(a), sn_ok(b),
    ensures
        s_end(b) ==> s_end(a),
        s_end(b) && s_end_write(b) ==> s_end_write(a),
{
}

/// The node of a slot that ends its own protector: the end access is local to it and changes
/// nothing.
pub proof fn lemma_end_self(n: WNode)
    requires sn_ok(n), s_end(n),
    ensures w_local(n, s_end_write(n)) == Some(n),
{
}

/// The transitions keep `sn_ok`.
pub proof fn lemma_sn_local(n: WNode, wr: bool)
    requires sn_ok(n), w_local(n, wr) is Some,
    ensures sn_ok(w_local(n, wr)->Some_0),
{
}

pub proof fn lemma_sn_foreign(n: WNode, wr: bool)
    requires sn_ok(n), w_foreign(n, wr) is Some,
    ensures sn_ok(w_foreign(n, wr)->Some_0),
{
}

pub proof fn lemma_sn_unprotect(n: WNode)
    requires sn_ok(n),
    ensures sn_ok(w_unprotect(n)), !w_unprotect(n).protected,
{
}

/// The node of a new reference that fills a slot.
pub proof fn lemma_sn_new(g: Retag)
    requires !new_wnode(g).cell,
    ensures sn_ok(new_wnode(g)),
{
}

// =============================================================================================
// Part 2. An instance of the monitor: the slots `W` and `T`, both checked
// =============================================================================================
//
// One instance of Kani's watched-tag monitor (one tracked byte, one choice per retag), restricted
// to its slots `W` and `T`: the footprint runtime never fills the exposure slots in a proof (its
// havoc leaves them free) and fails closed on what reads them (wildcard accesses and exposures in
// a proof, and wildcard accesses after a stub). Both slots are checked here (`Ub(w)` says
// whether `W` is one that rejects); Kani reports `W`'s violations only, and Part 4 shows that the
// two agree on whether some instance fails.

/// The slot a retag's choice names.
pub enum Ch {
    W,
    T,
    No,
}

/// The slot whose own reference a pointer is (its protector end is exact).
pub enum Own {
    No,
    W,
    T,
}

/// A pointer at the tracked byte: whether `W` and `T` are above it (or are it), and whether it
/// is a slot's own reference; or a pointer whose tag the checks do not know.
pub enum SPtr {
    Tag { w: bool, t: bool, own: Own },
    Unknown,
}

pub struct SMon {
    pub w: Option<WNode>,
    pub t: Option<WNode>,
    /// `T` is a strict ancestor of `W`.
    pub tw: bool,
    /// `W` is a strict ancestor of `T`.
    pub wt: bool,
}

/// A configuration: the monitor and the pointer variables.
pub struct Cfg {
    pub m: SMon,
    pub env: Map<nat, SPtr>,
}

/// The result of a step or a run: the next configuration, undefined behavior (`true` if `W` is
/// a slot that rejects it), or a case the checks do not decide (unsupported).
pub enum SOut {
    Ok(Cfg),
    Ub(bool),
    Unsup,
}

pub open spec fn get(env: Map<nat, SPtr>, v: nat) -> SPtr {
    if env.dom().contains(v) { env[v] } else { SPtr::Unknown }
}

pub open spec fn bk(below: bool) -> K {
    if below { K::L } else { K::F }
}

/// Slot `n` rejects an access that reaches it as `k`.
pub open spec fn srej(n: Option<WNode>, k: K, wr: bool) -> bool {
    n is Some && kstep(n->Some_0, k, wr) is None
}

/// Slot `n` after an access that reaches it as `k` and that it takes.
pub open spec fn sadv(n: Option<WNode>, k: K, wr: bool) -> Option<WNode> {
    match n {
        Some(x) => match kstep(x, k, wr) {
            Some(y) => Some(y),
            None => Some(x),
        },
        None => None,
    }
}

/// An access that reaches `W` as `kw` and `T` as `kt`.
pub open spec fn sapply(m: SMon, kw: K, kt: K, wr: bool) -> SOut2 {
    if srej(m.w, kw, wr) || srej(m.t, kt, wr) {
        SOut2::Ub(srej(m.w, kw, wr))
    } else {
        SOut2::Ok(SMon { w: sadv(m.w, kw, wr), t: sadv(m.t, kt, wr), tw: m.tw, wt: m.wt })
    }
}

/// The result of a monitor transition.
pub enum SOut2 {
    Ok(SMon),
    Ub(bool),
}

/// The access of a pointer (`Tag`) at the tracked byte.
pub open spec fn sacc(m: SMon, w: bool, t: bool, wr: bool) -> SOut2 {
    sapply(m, bk(w), bk(t), wr)
}

/// The monitor after a retag's new tag, from a parent with bits `w`, `t`: the slot the choice
/// names gets the new tag if it is free (`T` only for a protected retag), and the new pointer.
pub open spec fn sfill(m: SMon, w: bool, t: bool, g: Retag, ch: Ch) -> (SMon, SPtr) {
    if ch is W && m.w is None {
        (SMon { w: Some(new_wnode(g)), tw: t, wt: false, ..m }, SPtr::Tag { w: true, t, own: Own::W })
    } else if ch is T && m.t is None && g.is_protected {
        (SMon { t: Some(new_wnode(g)), wt: w, tw: false, ..m }, SPtr::Tag { w, t: true, own: Own::T })
    } else {
        (m, SPtr::Tag { w, t, own: Own::No })
    }
}

pub open spec fn set(c: Cfg, v: nat, p: SPtr) -> Cfg {
    Cfg { m: c.m, env: c.env.insert(v, p) }
}

pub open spec fn mk(m: SMon, env: Map<nat, SPtr>) -> Cfg {
    Cfg { m, env }
}

/// A retag (Kani's `aliasing_new_borrow` with the read before it).
pub open spec fn sretag(c: Cfg, dst: nat, src: nat, g: Retag, ch: Ch) -> SOut {
    let reads = g.covers && !new_is_cell(g);
    match get(c.env, src) {
        SPtr::Unknown => if reads { SOut::Unsup } else { SOut::Ok(set(c, dst, SPtr::Unknown)) },
        SPtr::Tag { w, t, own } => {
            let r = if reads { sacc(c.m, w, t, false) } else { SOut2::Ok(c.m) };
            match r {
                SOut2::Ub(x) => SOut::Ub(x),
                SOut2::Ok(m1) => if new_is_cell(g) {
                    SOut::Ok(mk(m1, c.env.insert(dst, SPtr::Tag { w, t, own: Own::No })))
                } else {
                    let (m2, p) = sfill(m1, w, t, g, ch);
                    SOut::Ok(mk(m2, c.env.insert(dst, p)))
                },
            }
        },
    }
}

/// How the end access of `W`'s protector reaches `T`: local if `T` is above `W`, not at all if
/// it is below (a descendant), foreign otherwise; and the other way round.
pub open spec fn kt_of_w_end(m: SMon) -> K {
    if m.tw { K::L } else if m.wt { K::N } else { K::F }
}

pub open spec fn kw_of_t_end(m: SMon) -> K {
    if m.wt { K::L } else if m.tw { K::N } else { K::F }
}

pub open spec fn unprot_w(m: SMon) -> SMon {
    SMon { w: Some(w_unprotect(m.w->Some_0)), ..m }
}

pub open spec fn unprot_t(m: SMon) -> SMon {
    SMon { t: Some(w_unprotect(m.t->Some_0)), ..m }
}

/// The end of the protector of the tag in `v` (`watched_end_protector`): exact for a slot's own
/// reference, skipped otherwise.
pub open spec fn send(c: Cfg, v: nat) -> SOut {
    match get(c.env, v) {
        SPtr::Tag { own: Own::W, .. } => if c.m.w is None {
            SOut::Ok(c)
        } else if s_end(c.m.w->Some_0) {
            match sapply(c.m, K::L, kt_of_w_end(c.m), s_end_write(c.m.w->Some_0)) {
                SOut2::Ub(x) => SOut::Ub(x),
                SOut2::Ok(m1) => SOut::Ok(mk(unprot_w(m1), c.env)),
            }
        } else {
            SOut::Ok(mk(unprot_w(c.m), c.env))
        },
        SPtr::Tag { own: Own::T, .. } => if c.m.t is None {
            SOut::Ok(c)
        } else if s_end(c.m.t->Some_0) {
            match sapply(c.m, kw_of_t_end(c.m), K::L, s_end_write(c.m.t->Some_0)) {
                SOut2::Ub(x) => SOut::Ub(x),
                SOut2::Ok(m1) => SOut::Ok(mk(unprot_t(m1), c.env)),
            }
        } else {
            SOut::Ok(mk(unprot_t(c.m), c.env))
        },
        _ => SOut::Ok(c),
    }
}

/// A strongly protected slot that is initialized makes a deallocation undefined behavior.
pub open spec fn strong_init(n: Option<WNode>) -> bool {
    n is Some && n->Some_0.protected && n->Some_0.strong && n->Some_0.initialized
}

pub open spec fn sdealloc(c: Cfg, v: nat) -> SOut {
    match get(c.env, v) {
        SPtr::Unknown => SOut::Unsup,
        SPtr::Tag { w, t, .. } => match sacc(c.m, w, t, true) {
            SOut2::Ub(x) => SOut::Ub(x),
            SOut2::Ok(m1) => if strong_init(m1.w) || strong_init(m1.t) {
                SOut::Ub(strong_init(m1.w))
            } else {
                SOut::Ok(mk(m1, c.env))
            },
        },
    }
}

/// The events at the tracked byte, over pointer variables.
pub enum Stmt {
    /// An access through the pointer in `v`.
    Acc { v: nat, wr: bool },
    /// `dst` := a reference created from the pointer in `src`.
    Retag { dst: nat, src: nat, g: Retag },
    /// The end of the protector of the tag in `v`.
    End { v: nat },
    /// The deallocation of the tracked byte's memory through `v`.
    Dealloc { v: nat },
    /// `dst` := the pointer in `src`.
    Copy { dst: nat, src: nat },
    /// `dst` := the pointer in `src` as a raw pointer argument the callee receives: the same bits,
    /// and never a slot's own reference (Kani ends a protector only through the tag local of the
    /// function's own entry retag, never through a copy of a raw argument).
    Pass { dst: nat, src: nat },
    /// `dst` := a pointer whose tag the checks do not know (a value havoc, memory whose tags were
    /// forgotten).
    Forget { dst: nat },
    /// `dst` := a pointer with the allocation's root tag (an address-taken local, a static).
    Root { dst: nat },
    /// An access through a pointer created from an integer or of a wildcard tree.
    Wild,
    /// The check of a footprint stub's gate that the pointer in `v` has a tag the checks know
    /// (the theorem's `args_known`; nothing when `on` is false): undecided where it does not.
    Check { v: nat, on: bool },
    /// The exposure of the pointer in `v` (a pointer into the tracked allocation): it changes
    /// neither slot.
    Expose { v: nat },
    /// A call through a function pointer, a `dyn` method or the drop of a trait object: a
    /// marker the instrumentation emits before the call. Outside a footprint's proof it
    /// changes nothing (the callee's events follow it); in the proof it is undecided.
    Indirect,
    /// A footprint stub's keep (`fp_keep_new`): `dst` := a new borrow of the pointer in
    /// `src`, without an access (the footprint lists its read), unprotected, which may fill `W`
    /// only; where it fills `W`, `W`'s node becomes the declared one, `node` (`watched_lower`).
    /// From an unknown source the new pointer is unknown. The kept pointer is never a protector
    /// variable (protectors end through entry tag locals), so whether it is `W`'s own reference is
    /// not observable: the model gives it as a plain pointer.
    Keep { dst: nat, src: nat, node: WNode },
}

/// A node a keep may declare (`watched_lower`): unprotected, initialized, no `Cell`, not a
/// conflicted Reserved.
pub open spec fn decl_ok(n: WNode) -> bool {
    &&& !n.protected && !n.strong && n.initialized && !n.cell
    &&& !(n.perm matches Perm::Reserved { conflicted: true, .. })
}

/// A keep's step (`fp_keep_new`).
pub open spec fn skeep(c: Cfg, dst: nat, src: nat, node: WNode, ch: Ch) -> SOut {
    if !decl_ok(node) {
        SOut::Unsup
    } else {
        match get(c.env, src) {
            SPtr::Unknown => SOut::Ok(set(c, dst, SPtr::Unknown)),
            SPtr::Tag { w, t, .. } => if ch is W && c.m.w is None {
                SOut::Ok(mk(SMon { w: Some(node), tw: t, wt: false, ..c.m }, c.env.insert(dst,
                    SPtr::Tag { w: true, t, own: Own::No })))
            } else {
                SOut::Ok(set(c, dst, SPtr::Tag { w, t, own: Own::No }))
            },
        }
    }
}

/// A pointer with the same bits that is no slot's own reference.
pub open spec fn plain(p: SPtr) -> SPtr {
    match p {
        SPtr::Tag { w, t, .. } => SPtr::Tag { w, t, own: Own::No },
        SPtr::Unknown => SPtr::Unknown,
    }
}

pub open spec fn sstep(c: Cfg, s: Stmt, ch: Ch) -> SOut {
    match s {
        Stmt::Acc { v, wr } => match get(c.env, v) {
            SPtr::Unknown => SOut::Unsup,
            SPtr::Tag { w, t, .. } => match sacc(c.m, w, t, wr) {
                SOut2::Ub(x) => SOut::Ub(x),
                SOut2::Ok(m1) => SOut::Ok(mk(m1, c.env)),
            },
        },
        Stmt::Retag { dst, src, g } => sretag(c, dst, src, g, ch),
        Stmt::End { v } => send(c, v),
        Stmt::Dealloc { v } => sdealloc(c, v),
        Stmt::Copy { dst, src } => SOut::Ok(set(c, dst, get(c.env, src))),
        Stmt::Pass { dst, src } => SOut::Ok(set(c, dst, plain(get(c.env, src)))),
        Stmt::Forget { dst } => SOut::Ok(set(c, dst, SPtr::Unknown)),
        Stmt::Root { dst } => SOut::Ok(set(c, dst, SPtr::Tag { w: false, t: false, own: Own::No })),
        Stmt::Wild => SOut::Unsup,
        Stmt::Check { v, on } => if on && get(c.env, v) is Unknown { SOut::Unsup } else { SOut::Ok(c) },
        Stmt::Expose { .. } => SOut::Ok(c),
        Stmt::Indirect => SOut::Ok(c),
        Stmt::Keep { dst, src, node } => skeep(c, dst, src, node, ch),
    }
}

/// A run: the statements in order with one choice each, stopped at the first result that is not
/// `Ok`.
pub open spec fn run(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>) -> SOut
    decreases ss.len(),
{
    if ss.len() == 0 {
        SOut::Ok(c)
    } else {
        match sstep(c, ss[0], chs[0]) {
            SOut::Ok(c2) => run(c2, ss.drop_first(), chs.drop_first()),
            o => o,
        }
    }
}

pub open spec fn failed(o: SOut) -> bool {
    !(o is Ok)
}

pub proof fn lemma_run_append(c: Cfg, s1: Seq<Stmt>, s2: Seq<Stmt>, ch1: Seq<Ch>, ch2: Seq<Ch>)
    requires ch1.len() == s1.len(),
    ensures
        run(c, s1 + s2, ch1 + ch2) == (match run(c, s1, ch1) {
            SOut::Ok(c1) => run(c1, s2, ch2),
            o => o,
        }),
    decreases s1.len(),
{
    if s1.len() > 0 {
        assert((s1 + s2)[0] == s1[0]);
        assert((ch1 + ch2)[0] == ch1[0]);
        assert((s1 + s2).drop_first() == s1.drop_first() + s2);
        assert((ch1 + ch2).drop_first() == ch1.drop_first() + ch2);
        match sstep(c, s1[0], ch1[0]) {
            SOut::Ok(c2) => {
                lemma_run_append(c2, s1.drop_first(), s2, ch1.drop_first(), ch2);
            },
            _ => {},
        }
    } else {
        assert(s1 + s2 == s2);
        assert(ch1 + ch2 == ch2);
    }
}

// ---------------------------------------------------------------------------------------------
// The invariant of reachable configurations
// ---------------------------------------------------------------------------------------------

/// The slots hold nodes a run can reach, and their relation is a forest.
pub open spec fn mon_ok(m: SMon) -> bool {
    &&& (m.w is Some ==> sn_ok(m.w->Some_0))
    &&& (m.t is Some ==> sn_ok(m.t->Some_0))
    &&& (m.tw || m.wt) ==> (m.w is Some && m.t is Some)
    &&& !(m.tw && m.wt)
}

/// A pointer's bits name filled slots and are closed under the slots' ancestors; an own
/// reference has its slot's bit, and the other slot's bit exactly when that slot is above it.
pub open spec fn ptr_ok(m: SMon, p: SPtr) -> bool {
    match p {
        SPtr::Tag { w, t, own } => {
            &&& w ==> m.w is Some
            &&& t ==> m.t is Some
            &&& (m.tw && w) ==> t
            &&& (m.wt && t) ==> w
            &&& own is W ==> (m.w is Some && w && t == m.tw)
            &&& own is T ==> (m.t is Some && t && w == m.wt)
        },
        SPtr::Unknown => true,
    }
}

pub open spec fn env_ok(m: SMon, env: Map<nat, SPtr>) -> bool {
    forall|v: nat| env.dom().contains(v) ==> ptr_ok(m, #[trigger] env[v])
}

/// A protected slot's ancestor among the slots has seen what it saw (`anc_ok`).
pub open spec fn anc_inv(m: SMon) -> bool {
    &&& (m.tw && m.w->Some_0.protected) ==> anc_ok(m.w->Some_0, m.t->Some_0)
    &&& (m.wt && m.t->Some_0.protected) ==> anc_ok(m.t->Some_0, m.w->Some_0)
}

pub open spec fn cinv(c: Cfg) -> bool {
    mon_ok(c.m) && env_ok(c.m, c.env) && anc_inv(c.m)
}

/// The access kinds an access through a pointer gives the slots respect the slots' relation.
pub open spec fn kinds_ok(m: SMon, kw: K, kt: K) -> bool {
    &&& m.tw ==> ((kw is L ==> kt is L) && (kt is F ==> kw is F))
    &&& m.wt ==> ((kt is L ==> kw is L) && (kw is F ==> kt is F))
}

pub proof fn lemma_sapply_inv(m: SMon, kw: K, kt: K, wr: bool)
    requires mon_ok(m), anc_inv(m), kinds_ok(m, kw, kt), sapply(m, kw, kt, wr) is Ok,
    ensures ({
        let m1 = sapply(m, kw, kt, wr)->Ok_0;
        &&& mon_ok(m1) && anc_inv(m1)
        &&& m1.w is Some == m.w is Some && m1.t is Some == m.t is Some
        &&& m1.tw == m.tw && m1.wt == m.wt
        &&& m1.w is Some ==> (m1.w->Some_0.protected == m.w->Some_0.protected)
        &&& m1.t is Some ==> (m1.t->Some_0.protected == m.t->Some_0.protected)
    }),
{
    let m1 = sapply(m, kw, kt, wr)->Ok_0;
    if m.w is Some {
        let n = m.w->Some_0;
        match kw {
            K::L => lemma_sn_local(n, wr),
            K::F => lemma_sn_foreign(n, wr),
            K::N => {},
        }
    }
    if m.t is Some {
        let n = m.t->Some_0;
        match kt {
            K::L => lemma_sn_local(n, wr),
            K::F => lemma_sn_foreign(n, wr),
            K::N => {},
        }
    }
    if m.tw && m.w->Some_0.protected {
        lemma_anc_ok_step(m.w->Some_0, m.t->Some_0, kw, kt, wr);
    }
    if m.wt && m.t->Some_0.protected {
        lemma_anc_ok_step(m.t->Some_0, m.w->Some_0, kt, kw, wr);
    }
}

/// `ptr_ok` depends on the slots being filled and on the relation only.
pub open spec fn same_shape(m: SMon, m1: SMon) -> bool {
    m1.w is Some == m.w is Some && m1.t is Some == m.t is Some && m1.tw == m.tw && m1.wt == m.wt
}

pub proof fn lemma_env_shape(m: SMon, m1: SMon, env: Map<nat, SPtr>)
    requires env_ok(m, env), same_shape(m, m1),
    ensures env_ok(m1, env),
{
    assert forall|v: nat| env.dom().contains(v) implies ptr_ok(m1, #[trigger] env[v]) by {
        assert(ptr_ok(m, env[v]));
    }
}

pub proof fn lemma_env_insert(m: SMon, env: Map<nat, SPtr>, v: nat, p: SPtr)
    requires env_ok(m, env), ptr_ok(m, p),
    ensures env_ok(m, env.insert(v, p)),
{
    assert forall|x: nat| env.insert(v, p).dom().contains(x) implies ptr_ok(m,
        #[trigger] env.insert(v, p)[x]) by {
        if x != v {
            assert(ptr_ok(m, env[x]));
        }
    }
}

pub proof fn lemma_get_ok(m: SMon, env: Map<nat, SPtr>, v: nat)
    requires env_ok(m, env),
    ensures ptr_ok(m, get(env, v)),
{
    if env.dom().contains(v) {
        assert(ptr_ok(m, env[v]));
    }
}

/// The kinds of an access through a pointer whose bits are closed.
pub proof fn lemma_kinds_ptr(m: SMon, w: bool, t: bool, own: Own)
    requires mon_ok(m), ptr_ok(m, SPtr::Tag { w, t, own }),
    ensures kinds_ok(m, bk(w), bk(t)),
{
}

pub proof fn lemma_fill_inv(m: SMon, env: Map<nat, SPtr>, w: bool, t: bool, own: Own, g: Retag,
    ch: Ch, covered: bool)
    requires
        mon_ok(m), anc_inv(m), env_ok(m, env), ptr_ok(m, SPtr::Tag { w, t, own }),
        !new_is_cell(g),
        // A retag that covers the byte read through its parent first: the slots above it are
        // initialized and not Disabled.
        g.covers ==> (t && m.t is Some ==> (m.t->Some_0.initialized && m.t->Some_0.perm
            != Perm::Disabled)),
        g.covers ==> (w && m.w is Some ==> (m.w->Some_0.initialized && m.w->Some_0.perm
            != Perm::Disabled)),
    ensures ({
        let (m2, p) = sfill(m, w, t, g, ch);
        mon_ok(m2) && anc_inv(m2) && env_ok(m2, env) && ptr_ok(m2, p)
    }),
{
    let (m2, p) = sfill(m, w, t, g, ch);
    lemma_sn_new(g);
    assert forall|v: nat| env.dom().contains(v) implies ptr_ok(m2, #[trigger] env[v]) by {
        assert(ptr_ok(m, env[v]));
    }
}

pub proof fn lemma_retag_inv(c: Cfg, dst: nat, src: nat, g: Retag, ch: Ch)
    requires cinv(c), sretag(c, dst, src, g, ch) is Ok,
    ensures cinv(sretag(c, dst, src, g, ch)->Ok_0),
{
    lemma_get_ok(c.m, c.env, src);
    match get(c.env, src) {
        SPtr::Unknown => {
            lemma_env_insert(c.m, c.env, dst, SPtr::Unknown);
        },
        SPtr::Tag { w, t, own } => {
            let reads = g.covers && !new_is_cell(g);
            let m1 = if reads { sacc(c.m, w, t, false)->Ok_0 } else { c.m };
            if reads {
                lemma_kinds_ptr(c.m, w, t, own);
                lemma_sapply_inv(c.m, bk(w), bk(t), false);
                lemma_env_shape(c.m, m1, c.env);
            }
            assert(ptr_ok(m1, SPtr::Tag { w, t, own }));
            if new_is_cell(g) {
                lemma_env_insert(m1, c.env, dst, SPtr::Tag { w, t, own: Own::No });
            } else {
                if reads && w && m1.w is Some {
                    lemma_sn_local(c.m.w->Some_0, false);
                }
                if reads && t && m1.t is Some {
                    lemma_sn_local(c.m.t->Some_0, false);
                }
                lemma_fill_inv(m1, c.env, w, t, own, g, ch, reads);
                let (m2, p) = sfill(m1, w, t, g, ch);
                lemma_env_insert(m2, c.env, dst, p);
            }
        },
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_end_inv(c: Cfg, v: nat)
    requires cinv(c), send(c, v) is Ok,
    ensures cinv(send(c, v)->Ok_0),
{
    lemma_get_ok(c.m, c.env, v);
    match get(c.env, v) {
        SPtr::Tag { own: Own::W, .. } => {
            if c.m.w is Some {
                let n = c.m.w->Some_0;
                let m1 = if s_end(n) {
                    sapply(c.m, K::L, kt_of_w_end(c.m), s_end_write(n))->Ok_0
                } else {
                    c.m
                };
                if s_end(n) {
                    lemma_sapply_inv(c.m, K::L, kt_of_w_end(c.m), s_end_write(n));
                    lemma_end_self(n);
                }
                lemma_sn_unprotect(m1.w->Some_0);
                lemma_env_shape(c.m, unprot_w(m1), c.env);
            }
        },
        SPtr::Tag { own: Own::T, .. } => {
            if c.m.t is Some {
                let n = c.m.t->Some_0;
                let m1 = if s_end(n) {
                    sapply(c.m, kw_of_t_end(c.m), K::L, s_end_write(n))->Ok_0
                } else {
                    c.m
                };
                if s_end(n) {
                    lemma_sapply_inv(c.m, kw_of_t_end(c.m), K::L, s_end_write(n));
                    lemma_end_self(n);
                }
                lemma_sn_unprotect(m1.t->Some_0);
                lemma_env_shape(c.m, unprot_t(m1), c.env);
            }
        },
        _ => {},
    }
}

/// Every step keeps the invariant.
#[verifier::spinoff_prover]
pub proof fn lemma_step_inv(c: Cfg, s: Stmt, ch: Ch)
    requires cinv(c), sstep(c, s, ch) is Ok,
    ensures cinv(sstep(c, s, ch)->Ok_0),
{
    match s {
        Stmt::Acc { v, wr } => {
            lemma_get_ok(c.m, c.env, v);
            if let SPtr::Tag { w, t, own } = get(c.env, v) {
                lemma_kinds_ptr(c.m, w, t, own);
                lemma_sapply_inv(c.m, bk(w), bk(t), wr);
                lemma_env_shape(c.m, sapply(c.m, bk(w), bk(t), wr)->Ok_0, c.env);
            }
        },
        Stmt::Retag { dst, src, g } => lemma_retag_inv(c, dst, src, g, ch),
        Stmt::End { v } => lemma_end_inv(c, v),
        Stmt::Dealloc { v } => {
            lemma_get_ok(c.m, c.env, v);
            if let SPtr::Tag { w, t, own } = get(c.env, v) {
                lemma_kinds_ptr(c.m, w, t, own);
                lemma_sapply_inv(c.m, bk(w), bk(t), true);
                lemma_env_shape(c.m, sapply(c.m, bk(w), bk(t), true)->Ok_0, c.env);
            }
        },
        Stmt::Copy { dst, src } => {
            lemma_get_ok(c.m, c.env, src);
            lemma_env_insert(c.m, c.env, dst, get(c.env, src));
        },
        Stmt::Pass { dst, src } => {
            lemma_get_ok(c.m, c.env, src);
            lemma_env_insert(c.m, c.env, dst, plain(get(c.env, src)));
        },
        Stmt::Forget { dst } => {
            lemma_env_insert(c.m, c.env, dst, SPtr::Unknown);
        },
        Stmt::Root { dst } => {
            lemma_env_insert(c.m, c.env, dst, SPtr::Tag { w: false, t: false, own: Own::No });
        },
        _ => {},
    }
}

pub proof fn lemma_run_inv(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires cinv(c), run(c, ss, chs) is Ok,
    ensures cinv(run(c, ss, chs)->Ok_0),
    decreases ss.len(),
{
    if ss.len() > 0 {
        lemma_step_inv(c, ss[0], chs[0]);
        lemma_run_inv(sstep(c, ss[0], chs[0])->Ok_0, ss.drop_first(), chs.drop_first());
    }
}

// =============================================================================================
// Part 3. After the call: the stub's run stays at or below the body's
// =============================================================================================
//
// `rel(b, s, dw, dt, pv)` relates a configuration `b` of the program with the body to a
// configuration `s` of the program with the stub, at the same point after the call. A variable
// is clean (the stub has the body's pointer) or tainted (the stub's pointer is unknown: a value
// the stub havocked, or memory whose tags it forgot). A slot is clean (filled in both or in
// neither, with the stub's node at or below the body's) or dead (`dw`, `dt`: it holds a tag no
// clean pointer is below, which is not protected or not initialized, in each run that fills it).

/// A node that no access from elsewhere can make undefined behavior.
pub open spec fn harmless(n: WNode) -> bool {
    !n.protected || !n.initialized
}

pub open spec fn srel(b: Option<WNode>, s: Option<WNode>, dead: bool) -> bool {
    if dead {
        b is Some && harmless(b->Some_0) && (s is Some ==> harmless(s->Some_0))
    } else {
        (b is Some == s is Some) && (b is Some ==> dom(s->Some_0, b->Some_0))
    }
}

pub open spec fn no_w(p: SPtr) -> bool {
    match p {
        SPtr::Tag { w, own, .. } => !w && !(own is W),
        SPtr::Unknown => true,
    }
}

pub open spec fn no_t(p: SPtr) -> bool {
    match p {
        SPtr::Tag { t, own, .. } => !t && !(own is T),
        SPtr::Unknown => true,
    }
}

/// Every variable is clean or tainted; clean pointers are below no dead slot.
pub open spec fn is_own_w(p: SPtr) -> bool {
    p matches SPtr::Tag { own: Own::W, .. }
}

pub open spec fn is_own_t(p: SPtr) -> bool {
    p matches SPtr::Tag { own: Own::T, .. }
}

/// Every variable is clean or tainted; clean pointers are below no dead slot; the own reference
/// of a clean slot is clean.
pub open spec fn var_rel(bp: SPtr, sp: SPtr, dw: bool, dt: bool, inpv: bool) -> bool {
    &&& sp == bp || sp is Unknown
    &&& sp == bp ==> ((dw ==> no_w(bp)) && (dt ==> no_t(bp)))
    &&& (inpv && is_own_w(bp) && !dw) ==> sp == bp
    &&& (inpv && is_own_t(bp) && !dt) ==> sp == bp
}

/// `pv`: the protector variables, the only ones protector ends go through (Kani ends a
/// protector through the tag local of the function's entry retag).
pub open spec fn env_rel(be: Map<nat, SPtr>, se: Map<nat, SPtr>, dw: bool, dt: bool, pv: ISet<nat>)
    -> bool {
    forall|v: nat| var_rel(#[trigger] get(be, v), get(se, v), dw, dt, pv.contains(v))
}

pub open spec fn rel(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>) -> bool {
    &&& cinv(b) && cinv(s)
    &&& env_rel(b.env, s.env, dw, dt, pv)
    &&& srel(b.m.w, s.m.w, dw)
    &&& srel(b.m.t, s.m.t, dt)
    &&& (!dw && !dt) ==> (b.m.tw == s.m.tw && b.m.wt == s.m.wt)
    // A dead slot is above no clean slot.
    &&& (dw && !dt) ==> (!b.m.wt && !s.m.wt)
    &&& (dt && !dw) ==> (!b.m.tw && !s.m.tw)
}

/// Protector ends go through protector variables, which are never the destination of a copy.
pub open spec fn stmt_ok(st: Stmt, pv: ISet<nat>) -> bool {
    &&& (st matches Stmt::End { v } ==> pv.contains(v))
    &&& (st matches Stmt::Copy { dst, .. } ==> !pv.contains(dst))
}

/// One slot, one access reaching it as `k` in both runs.
pub proof fn lemma_srel_step(b: Option<WNode>, s: Option<WNode>, dead: bool, k: K, wr: bool)
    requires
        srel(b, s, dead),
        b is Some ==> sn_ok(b->Some_0),
        s is Some ==> sn_ok(s->Some_0),
        dead ==> !(k is L),
    ensures
        srej(b, k, wr) ==> srej(s, k, wr),
        !dead ==> (!srej(b, k, wr) && !srej(s, k, wr)) ==> srel(sadv(b, k, wr), sadv(s, k, wr),
            dead),
        dead ==> !srej(b, k, wr) && !srej(s, k, wr) && srel(sadv(b, k, wr), sadv(s, k, wr), dead),
{
    if b is Some && s is Some && !dead {
        match k {
            K::L => lemma_dom_local(s->Some_0, b->Some_0, wr),
            K::F => lemma_dom_foreign(s->Some_0, b->Some_0, wr),
            K::N => {},
        }
    }
}

/// An access through a pointer both runs have, with the same kinds for both runs' slots.
pub proof fn lemma_rel_apply(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, kw: K, kt: K, wr: bool)
    requires
        rel(b, s, dw, dt, pv),
        dw ==> !(kw is L),
        dt ==> !(kt is L),
    ensures
        sapply(b.m, kw, kt, wr) is Ub ==> sapply(s.m, kw, kt, wr) is Ub,
        (sapply(b.m, kw, kt, wr) is Ok && sapply(s.m, kw, kt, wr) is Ok) ==> ({
            let bm = sapply(b.m, kw, kt, wr)->Ok_0;
            let sm = sapply(s.m, kw, kt, wr)->Ok_0;
            srel(bm.w, sm.w, dw) && srel(bm.t, sm.t, dt)
        }),
{
    lemma_srel_step(b.m.w, s.m.w, dw, kw, wr);
    lemma_srel_step(b.m.t, s.m.t, dt, kt, wr);
}

/// The stub's choice at a retag: the body's, unless the body's run has that slot filled (then
/// the stub leaves a slot that is dead in the body free).
pub open spec fn adj(m: SMon, ch: Ch) -> Ch {
    if (ch is W && m.w is Some) || (ch is T && m.t is Some) { Ch::No } else { ch }
}

/// The body's run fills `W` (or `T`) at a retag from a pointer that is unknown in the stub's run:
/// the stub's run fills nothing there, and the slot is dead from then on.
pub open spec fn fills_dead_w(b: Cfg, s: Cfg, st: Stmt, ch: Ch) -> bool {
    ||| (st matches Stmt::Retag { src, g, .. } && get(s.env, src) is Unknown && get(b.env, src) is Tag
        && !new_is_cell(g) && ch is W && b.m.w is None)
    ||| (st matches Stmt::Keep { src, node, .. } && get(s.env, src) is Unknown && get(b.env, src)
        is Tag && decl_ok(node) && ch is W && b.m.w is None)
}

pub open spec fn fills_dead_t(b: Cfg, s: Cfg, st: Stmt, ch: Ch) -> bool {
    st matches Stmt::Retag { src, g, .. } && get(s.env, src) is Unknown && get(b.env, src) is Tag
        && !new_is_cell(g) && ch is T && b.m.t is None && g.is_protected
}

/// The dead slots after a step.
pub open spec fn dwn(b: Cfg, s: Cfg, dw: bool, st: Stmt, ch: Ch) -> bool {
    dw || fills_dead_w(b, s, st, ch)
}

pub open spec fn dtn(b: Cfg, s: Cfg, dt: bool, st: Stmt, ch: Ch) -> bool {
    dt || fills_dead_t(b, s, st, ch)
}

/// One step of both runs: a failure of the body's is one of the stub's; if both go on, they stay
/// related, a slot becoming dead only where the body's run fills it from a pointer the stub's run
/// does not know (`dwn`, `dtn`).
pub open spec fn sim_ok(b: Cfg, s: Cfg, dw: bool, dt: bool, st: Stmt, ch: Ch, pv: ISet<nat>) -> bool {
    &&& failed(sstep(b, st, ch)) ==> failed(sstep(s, st, adj(b.m, ch)))
    &&& (sstep(b, st, ch) is Ok && sstep(s, st, adj(b.m, ch)) is Ok) ==> rel(sstep(b, st, ch)->Ok_0,
        sstep(s, st, adj(b.m, ch))->Ok_0, dwn(b, s, dw, st, ch), dtn(b, s, dt, st, ch), pv)
}

pub proof fn lemma_env_rel_insert(be: Map<nat, SPtr>, se: Map<nat, SPtr>, dw: bool, dt: bool,
    pv: ISet<nat>, v: nat, bp: SPtr, sp: SPtr)
    requires env_rel(be, se, dw, dt, pv), var_rel(bp, sp, dw, dt, pv.contains(v)),
    ensures env_rel(be.insert(v, bp), se.insert(v, sp), dw, dt, pv),
{
    assert forall|x: nat| var_rel(#[trigger] get(be.insert(v, bp), x), get(se.insert(v, sp), x),
        dw, dt, pv.contains(x)) by {
        if x != v {
            assert(var_rel(get(be, x), get(se, x), dw, dt, pv.contains(x)));
        }
    }
}

/// A slot that is free in the body's run becomes dead: no pointer of the body is below it yet.
pub proof fn lemma_env_rel_dead_w(be: Map<nat, SPtr>, se: Map<nat, SPtr>, dt: bool, pv: ISet<nat>,
    m: SMon)
    requires env_rel(be, se, false, dt, pv), env_ok(m, be), m.w is None,
    ensures env_rel(be, se, true, dt, pv),
{
    assert forall|x: nat| var_rel(#[trigger] get(be, x), get(se, x), true, dt, pv.contains(x)) by {
        assert(var_rel(get(be, x), get(se, x), false, dt, pv.contains(x)));
        lemma_get_ok(m, be, x);
    }
}

pub proof fn lemma_env_rel_dead_t(be: Map<nat, SPtr>, se: Map<nat, SPtr>, dw: bool, pv: ISet<nat>,
    m: SMon)
    requires env_rel(be, se, dw, false, pv), env_ok(m, be), m.t is None,
    ensures env_rel(be, se, dw, true, pv),
{
    assert forall|x: nat| var_rel(#[trigger] get(be, x), get(se, x), dw, true, pv.contains(x)) by {
        assert(var_rel(get(be, x), get(se, x), dw, false, pv.contains(x)));
        lemma_get_ok(m, be, x);
    }
}

pub proof fn lemma_var_rel(be: Map<nat, SPtr>, se: Map<nat, SPtr>, dw: bool, dt: bool,
    pv: ISet<nat>, v: nat)
    requires env_rel(be, se, dw, dt, pv),
    ensures var_rel(get(be, v), get(se, v), dw, dt, pv.contains(v)),
{
}

/// An access through a variable.
#[verifier::spinoff_prover]
pub proof fn lemma_sim_acc(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, v: nat, wr: bool, ch: Ch)
    requires rel(b, s, dw, dt, pv),
    ensures sim_ok(b, s, dw, dt, Stmt::Acc { v, wr }, ch, pv),
{
    let st = Stmt::Acc { v, wr };
    lemma_var_rel(b.env, s.env, dw, dt, pv, v);
    if let SPtr::Tag { w, t, own } = get(s.env, v) {
        lemma_rel_apply(b, s, dw, dt, pv, bk(w), bk(t), wr);
        if sstep(b, st, ch) is Ok && sstep(s, st, adj(b.m, ch)) is Ok {
            let b2 = sstep(b, st, ch)->Ok_0;
            let s2 = sstep(s, st, adj(b.m, ch))->Ok_0;
            lemma_step_inv(b, st, ch);
            lemma_step_inv(s, st, adj(b.m, ch));
            assert(rel(b2, s2, dw, dt, pv));
        }
    }
}

/// Copies, havocs, the root, wildcard accesses and exposures.
pub proof fn lemma_sim_simple(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, st: Stmt, ch: Ch)
    requires
        rel(b, s, dw, dt, pv),
        stmt_ok(st, pv),
        st is Copy || st is Pass || st is Forget || st is Root || st is Wild || st is Expose
            || st is Indirect || st is Check,
    ensures sim_ok(b, s, dw, dt, st, ch, pv),
{
    if let Stmt::Check { v, .. } = st {
        lemma_var_rel(b.env, s.env, dw, dt, pv, v);
    }
    if sstep(b, st, ch) is Ok && sstep(s, st, adj(b.m, ch)) is Ok {
        let b2 = sstep(b, st, ch)->Ok_0;
        let s2 = sstep(s, st, adj(b.m, ch))->Ok_0;
        lemma_step_inv(b, st, ch);
        lemma_step_inv(s, st, adj(b.m, ch));
        match st {
            Stmt::Copy { dst, src } => {
                lemma_var_rel(b.env, s.env, dw, dt, pv, src);
                lemma_env_rel_insert(b.env, s.env, dw, dt, pv, dst, get(b.env, src), get(s.env, src));
            },
            Stmt::Pass { dst, src } => {
                lemma_var_rel(b.env, s.env, dw, dt, pv, src);
                lemma_env_rel_insert(b.env, s.env, dw, dt, pv, dst, plain(get(b.env, src)), plain(
                    get(s.env, src)));
            },
            Stmt::Forget { dst } => {
                lemma_env_rel_insert(b.env, s.env, dw, dt, pv, dst, SPtr::Unknown, SPtr::Unknown);
            },
            Stmt::Root { dst } => {
                let r = SPtr::Tag { w: false, t: false, own: Own::No };
                lemma_env_rel_insert(b.env, s.env, dw, dt, pv, dst, r, r);
            },
            _ => {},
        }
        assert(rel(b2, s2, dw, dt, pv));
    }
}

/// A deallocation through a variable.
#[verifier::spinoff_prover]
pub proof fn lemma_sim_dealloc(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, v: nat, ch: Ch)
    requires rel(b, s, dw, dt, pv),
    ensures sim_ok(b, s, dw, dt, Stmt::Dealloc { v }, ch, pv),
{
    let st = Stmt::Dealloc { v };
    lemma_var_rel(b.env, s.env, dw, dt, pv, v);
    if let SPtr::Tag { w, t, own } = get(s.env, v) {
        lemma_rel_apply(b, s, dw, dt, pv, bk(w), bk(t), true);
        if sacc(b.m, w, t, true) is Ok && sacc(s.m, w, t, true) is Ok {
            let bm = sacc(b.m, w, t, true)->Ok_0;
            let sm = sacc(s.m, w, t, true)->Ok_0;
            assert(strong_init(bm.w) ==> strong_init(sm.w));
            assert(strong_init(bm.t) ==> strong_init(sm.t));
        }
        if sstep(b, st, ch) is Ok && sstep(s, st, adj(b.m, ch)) is Ok {
            let b2 = sstep(b, st, ch)->Ok_0;
            let s2 = sstep(s, st, adj(b.m, ch))->Ok_0;
            lemma_step_inv(b, st, ch);
            lemma_step_inv(s, st, adj(b.m, ch));
            assert(rel(b2, s2, dw, dt, pv));
        }
    }
}

/// The fill of a retag through a pointer both runs have (after its read, if any).
#[verifier::spinoff_prover]
pub proof fn lemma_sim_fill(bm: SMon, sm: SMon, be: Map<nat, SPtr>, se: Map<nat, SPtr>, dw: bool,
    dt: bool, pv: ISet<nat>, w: bool, t: bool, g: Retag, ch: Ch, dst: nat)
    requires
        rel(mk(bm, be), mk(sm, se), dw, dt, pv),
        dw ==> !w,
        dt ==> !t,
        !new_is_cell(g),
    ensures ({
        let (bm2, bp) = sfill(bm, w, t, g, ch);
        let (sm2, sp) = sfill(sm, w, t, g, adj(bm, ch));
        (cinv(mk(bm2, be.insert(dst, bp))) && cinv(mk(sm2, se.insert(dst, sp)))) ==> rel(mk(bm2,
            be.insert(dst, bp)), mk(sm2, se.insert(dst, sp)), dw, dt, pv)
    }),
{
    let (bm2, bp) = sfill(bm, w, t, g, ch);
    let (sm2, sp) = sfill(sm, w, t, g, adj(bm, ch));
    lemma_sn_new(g);
    lemma_dom_refl(new_wnode(g));
    assert(bp == sp);
    lemma_env_rel_insert(be, se, dw, dt, pv, dst, bp, sp);
}

/// A retag through a variable.
#[verifier::spinoff_prover]
pub proof fn lemma_sim_retag(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, dst: nat, src: nat, g: Retag,
    ch: Ch)
    requires rel(b, s, dw, dt, pv),
    ensures sim_ok(b, s, dw, dt, Stmt::Retag { dst, src, g }, ch, pv),
{
    let st = Stmt::Retag { dst, src, g };
    let ch2 = adj(b.m, ch);
    let reads = g.covers && !new_is_cell(g);
    lemma_var_rel(b.env, s.env, dw, dt, pv, src);
    match get(s.env, src) {
        SPtr::Unknown => {
            if !reads && sstep(b, st, ch) is Ok {
                let b2 = sstep(b, st, ch)->Ok_0;
                let s2 = sstep(s, st, ch2)->Ok_0;
                lemma_step_inv(b, st, ch);
                lemma_step_inv(s, st, ch2);
                match get(b.env, src) {
                    SPtr::Unknown => {
                        lemma_env_rel_insert(b.env, s.env, dw, dt, pv, dst, SPtr::Unknown,
                            SPtr::Unknown);
                        assert(rel(b2, s2, dw, dt, pv));
                    },
                    SPtr::Tag { w, t, own } => {
                        if new_is_cell(g) {
                            lemma_env_rel_insert(b.env, s.env, dw, dt, pv, dst, SPtr::Tag {
                                w,
                                t,
                                own: Own::No,
                            }, SPtr::Unknown);
                            assert(rel(b2, s2, dw, dt, pv));
                        } else {
                            let (bm2, bp) = sfill(b.m, w, t, g, ch);
                            if ch is W && b.m.w is None {
                                lemma_env_rel_dead_w(b.env, s.env, dt, pv, b.m);
                                lemma_env_rel_insert(b.env, s.env, true, dt, pv, dst, bp,
                                    SPtr::Unknown);
                                assert(rel(b2, s2, true, dt, pv));
                            } else if ch is T && b.m.t is None && g.is_protected {
                                lemma_env_rel_dead_t(b.env, s.env, dw, pv, b.m);
                                lemma_env_rel_insert(b.env, s.env, dw, true, pv, dst, bp,
                                    SPtr::Unknown);
                                assert(rel(b2, s2, dw, true, pv));
                            } else {
                                lemma_env_rel_insert(b.env, s.env, dw, dt, pv, dst, bp,
                                    SPtr::Unknown);
                                assert(rel(b2, s2, dw, dt, pv));
                            }
                        }
                    },
                }
            }
        },
        SPtr::Tag { w, t, own } => {
            assert(get(b.env, src) == get(s.env, src));
            if reads {
                lemma_rel_apply(b, s, dw, dt, pv, bk(w), bk(t), false);
            }
            if sstep(b, st, ch) is Ok && sstep(s, st, ch2) is Ok {
                let b2 = sstep(b, st, ch)->Ok_0;
                let s2 = sstep(s, st, ch2)->Ok_0;
                lemma_step_inv(b, st, ch);
                lemma_step_inv(s, st, ch2);
                let bm1 = if reads { sacc(b.m, w, t, false)->Ok_0 } else { b.m };
                let sm1 = if reads { sacc(s.m, w, t, false)->Ok_0 } else { s.m };
                if reads {
                    lemma_step_inv(b, Stmt::Acc { v: src, wr: false }, ch);
                    lemma_step_inv(s, Stmt::Acc { v: src, wr: false }, ch2);
                }
                assert(cinv(mk(bm1, b.env)));
                assert(cinv(mk(sm1, s.env)));
                assert(rel(mk(bm1, b.env), mk(sm1, s.env), dw, dt, pv));
                if new_is_cell(g) {
                    lemma_env_rel_insert(b.env, s.env, dw, dt, pv, dst, SPtr::Tag {
                        w,
                        t,
                        own: Own::No,
                    }, SPtr::Tag { w, t, own: Own::No });
                    assert(rel(b2, s2, dw, dt, pv));
                } else {
                    assert(adj(bm1, ch) == ch2);
                    lemma_sim_fill(bm1, sm1, b.env, s.env, dw, dt, pv, w, t, g, ch, dst);
                    assert(rel(b2, s2, dw, dt, pv));
                }
            }
        },
    }
}

/// A foreign read a node rejects, a node at or below it rejects as a foreign write.
pub proof fn lemma_dom_foreign_wr(a: WNode, b: WNode)
    requires dom(a, b), sn_ok(a), sn_ok(b), w_foreign(b, false) is None,
    ensures w_foreign(a, true) is None,
{
}

/// A local read a node rejects, a node at or below it rejects as a local write.
pub proof fn lemma_dom_local_wr(a: WNode, b: WNode)
    requires dom(a, b), sn_ok(a), sn_ok(b), w_local(b, false) is None,
    ensures w_local(a, true) is None,
{
}

/// The other slot at the end of a clean slot's protector: the body's end access of kind `wb`,
/// the stub's of kind `ws` (at least as strong: `es` happens if `eb` does, and is a write if
/// `eb`'s is), reaching it as `k`; when `k` is local, the slot is above the ending one in both
/// runs (`anc_ok` holds with the ending slots' nodes `pb`, `ps`).
pub proof fn lemma_other_end(b: Option<WNode>, s: Option<WNode>, dead: bool, k: K, eb: bool,
    wb: bool, es: bool, ws: bool, pb: WNode, ps: WNode)
    requires
        srel(b, s, dead),
        b is Some ==> sn_ok(b->Some_0),
        s is Some ==> sn_ok(s->Some_0),
        dead ==> !(k is L),
        eb ==> es,
        (eb && wb) ==> ws,
        eb ==> (s_end(pb) && wb == s_end_write(pb)),
        es ==> (s_end(ps) && ws == s_end_write(ps)),
        (k is L && b is Some && eb) ==> anc_ok(pb, b->Some_0),
        (k is L && s is Some && es) ==> anc_ok(ps, s->Some_0),
    ensures
        (eb && srej(b, k, wb)) ==> (es && srej(s, k, ws)),
        ({
            let b2 = if eb { sadv(b, k, wb) } else { b };
            let s2 = if es { sadv(s, k, ws) } else { s };
            (!(eb && srej(b, k, wb)) && !(es && srej(s, k, ws))) ==> srel(b2, s2, dead)
        }),
{
    if !dead && b is Some {
        let nb = b->Some_0;
        let ns = s->Some_0;
        match k {
            K::L => {
                if eb {
                    lemma_end_local_noop(pb, nb);
                }
                if es {
                    lemma_end_local_noop(ps, ns);
                }
            },
            K::F => {
                if eb && es && wb == ws {
                    lemma_dom_foreign(ns, nb, wb);
                } else if eb && es {
                    if w_foreign(nb, false) is None {
                        lemma_dom_foreign_wr(ns, nb);
                    } else if w_foreign(ns, true) is Some {
                        lemma_write_below_read(ns, nb);
                    }
                } else if es && w_foreign(ns, ws) is Some {
                    lemma_foreign_lowers(ns, ws);
                    lemma_sn_foreign(ns, ws);
                    lemma_dom_trans(w_foreign(ns, ws)->Some_0, ns, nb);
                }
            },
            K::N => {},
        }
    }
}

/// The end of the protector of a clean `W`'s own reference.
#[verifier::spinoff_prover]
pub proof fn lemma_sim_end_w(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, v: nat, ch: Ch)
    requires
        rel(b, s, dw, dt, pv),
        !dw,
        get(b.env, v) == get(s.env, v),
        is_own_w(get(b.env, v)),
    ensures sim_ok(b, s, dw, dt, Stmt::End { v }, ch, pv),
{
    let st = Stmt::End { v };
    let ch2 = adj(b.m, ch);
    lemma_get_ok(b.m, b.env, v);
    let nb = b.m.w->Some_0;
    let ns = s.m.w->Some_0;
    lemma_end_kind_dom(ns, nb);
    let eb = s_end(nb);
    let es = s_end(ns);
    let wb = s_end_write(nb);
    let ws = s_end_write(ns);
    let kb = kt_of_w_end(b.m);
    let ks = kt_of_w_end(s.m);
    if eb {
        lemma_end_self(nb);
    }
    if es {
        lemma_end_self(ns);
    }
    assert(!dt ==> kb == ks);
    assert(dt ==> !(kb is L) && !(ks is L));
    if !dt {
        lemma_other_end(b.m.t, s.m.t, dt, kb, eb, wb, es, ws, nb, ns);
    } else {
        if b.m.t is Some && eb {
            assert(!srej(b.m.t, kb, wb));
        }
        if s.m.t is Some && es {
            assert(!srej(s.m.t, ks, ws));
        }
    }
    if sstep(b, st, ch) is Ok && sstep(s, st, ch2) is Ok {
        let b2 = sstep(b, st, ch)->Ok_0;
        let s2 = sstep(s, st, ch2)->Ok_0;
        lemma_step_inv(b, st, ch);
        lemma_step_inv(s, st, ch2);
        lemma_dom_unprotect(ns, nb);
        assert(srel(b2.m.w, s2.m.w, dw));
        assert(srel(b2.m.t, s2.m.t, dt));
        assert(rel(b2, s2, dw, dt, pv));
    }
}

/// The end of the protector of a clean `T`'s own reference.
#[verifier::spinoff_prover]
pub proof fn lemma_sim_end_t(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, v: nat, ch: Ch)
    requires
        rel(b, s, dw, dt, pv),
        !dt,
        get(b.env, v) == get(s.env, v),
        is_own_t(get(b.env, v)),
    ensures sim_ok(b, s, dw, dt, Stmt::End { v }, ch, pv),
{
    let st = Stmt::End { v };
    let ch2 = adj(b.m, ch);
    lemma_get_ok(b.m, b.env, v);
    let nb = b.m.t->Some_0;
    let ns = s.m.t->Some_0;
    lemma_end_kind_dom(ns, nb);
    let eb = s_end(nb);
    let es = s_end(ns);
    let wb = s_end_write(nb);
    let ws = s_end_write(ns);
    let kb = kw_of_t_end(b.m);
    let ks = kw_of_t_end(s.m);
    if eb {
        lemma_end_self(nb);
    }
    if es {
        lemma_end_self(ns);
    }
    assert(!dw ==> kb == ks);
    assert(dw ==> !(kb is L) && !(ks is L));
    if !dw {
        lemma_other_end(b.m.w, s.m.w, dw, kb, eb, wb, es, ws, nb, ns);
    } else {
        if b.m.w is Some && eb {
            assert(!srej(b.m.w, kb, wb));
        }
        if s.m.w is Some && es {
            assert(!srej(s.m.w, ks, ws));
        }
    }
    if sstep(b, st, ch) is Ok && sstep(s, st, ch2) is Ok {
        let b2 = sstep(b, st, ch)->Ok_0;
        let s2 = sstep(s, st, ch2)->Ok_0;
        lemma_step_inv(b, st, ch);
        lemma_step_inv(s, st, ch2);
        lemma_dom_unprotect(ns, nb);
        assert(srel(b2.m.w, s2.m.w, dw));
        assert(srel(b2.m.t, s2.m.t, dt));
        assert(rel(b2, s2, dw, dt, pv));
    }
}

/// The end of a protector through a variable.
pub proof fn lemma_sim_end(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, v: nat, ch: Ch)
    requires rel(b, s, dw, dt, pv), pv.contains(v),
    ensures sim_ok(b, s, dw, dt, Stmt::End { v }, ch, pv),
{
    let st = Stmt::End { v };
    let ch2 = adj(b.m, ch);
    lemma_var_rel(b.env, s.env, dw, dt, pv, v);
    lemma_get_ok(b.m, b.env, v);
    if get(s.env, v) == get(b.env, v) && is_own_w(get(b.env, v)) {
        lemma_sim_end_w(b, s, dw, dt, pv, v, ch);
    } else if get(s.env, v) == get(b.env, v) && is_own_t(get(b.env, v)) {
        lemma_sim_end_t(b, s, dw, dt, pv, v, ch);
    } else {
        // Skipped in the stub's run; in the body's, a dead slot's end, or skipped too.
        if sstep(b, st, ch) is Ok && sstep(s, st, ch2) is Ok {
            let b2 = sstep(b, st, ch)->Ok_0;
            let s2 = sstep(s, st, ch2)->Ok_0;
            lemma_step_inv(b, st, ch);
            lemma_step_inv(s, st, ch2);
            if is_own_w(get(b.env, v)) {
                assert(dw);
                lemma_sn_unprotect(b.m.w->Some_0);
            }
            if is_own_t(get(b.env, v)) {
                assert(dt);
                lemma_sn_unprotect(b.m.t->Some_0);
            }
            assert(srel(b2.m.w, s2.m.w, dw));
            assert(srel(b2.m.t, s2.m.t, dt));
            assert(rel(b2, s2, dw, dt, pv));
        }
    }
}

/// Every step.
pub proof fn lemma_sim_step(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, st: Stmt, ch: Ch)
    requires rel(b, s, dw, dt, pv), stmt_ok(st, pv),
    ensures sim_ok(b, s, dw, dt, st, ch, pv),
{
    match st {
        Stmt::Acc { v, wr } => lemma_sim_acc(b, s, dw, dt, pv, v, wr, ch),
        Stmt::Retag { dst, src, g } => lemma_sim_retag(b, s, dw, dt, pv, dst, src, g, ch),
        Stmt::End { v } => lemma_sim_end(b, s, dw, dt, pv, v, ch),
        Stmt::Dealloc { v } => lemma_sim_dealloc(b, s, dw, dt, pv, v, ch),
        Stmt::Keep { dst, src, node } => lemma_sim_keep(b, s, dw, dt, pv, dst, src, node, ch),
        _ => lemma_sim_simple(b, s, dw, dt, pv, st, ch),
    }
}

/// A declared node is one a slot can hold.
pub proof fn lemma_decl_sn(n: WNode)
    requires decl_ok(n),
    ensures sn_ok(n),
{
}

/// A keep: as a retag without a read that may fill `W` only, with the declared node.
#[verifier::spinoff_prover]
pub proof fn lemma_sim_keep(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, dst: nat, src: nat,
    node: WNode, ch: Ch)
    requires rel(b, s, dw, dt, pv),
    ensures sim_ok(b, s, dw, dt, Stmt::Keep { dst, src, node }, ch, pv),
{
    let st = Stmt::Keep { dst, src, node };
    let ch2 = adj(b.m, ch);
    lemma_var_rel(b.env, s.env, dw, dt, pv, src);
    if decl_ok(node) {
        lemma_decl_sn(node);
        lemma_dom_refl(node);
        let b2 = sstep(b, st, ch)->Ok_0;
        let s2 = sstep(s, st, ch2)->Ok_0;
        lemma_step_inv(b, st, ch);
        lemma_step_inv(s, st, ch2);
        match get(s.env, src) {
            SPtr::Unknown => {
                match get(b.env, src) {
                    SPtr::Unknown => {
                        lemma_env_rel_insert(b.env, s.env, dw, dt, pv, dst, SPtr::Unknown,
                            SPtr::Unknown);
                        assert(rel(b2, s2, dw, dt, pv));
                    },
                    SPtr::Tag { w, t, own } => {
                        if ch is W && b.m.w is None {
                            lemma_env_rel_dead_w(b.env, s.env, dt, pv, b.m);
                            lemma_env_rel_insert(b.env, s.env, true, dt, pv, dst, SPtr::Tag { w: true, t,
                                own: Own::No }, SPtr::Unknown);
                            assert(rel(b2, s2, true, dt, pv));
                        } else {
                            lemma_env_rel_insert(b.env, s.env, dw, dt, pv, dst, SPtr::Tag { w, t, own:
                                Own::No }, SPtr::Unknown);
                            assert(rel(b2, s2, dw, dt, pv));
                        }
                    },
                }
            },
            SPtr::Tag { w, t, own } => {
                assert(get(b.env, src) == get(s.env, src));
                if ch is W && b.m.w is None {
                    let bp = SPtr::Tag { w: true, t, own: Own::No };
                    lemma_env_rel_insert(b.env, s.env, dw, dt, pv, dst, bp, bp);
                    assert(rel(b2, s2, dw, dt, pv));
                } else {
                    let bp = SPtr::Tag { w, t, own: Own::No };
                    lemma_env_rel_insert(b.env, s.env, dw, dt, pv, dst, bp, bp);
                    assert(rel(b2, s2, dw, dt, pv));
                }
            },
        }
    }
}

/// A run of the body's program that fails after the call has a run of the stub's that fails.
pub open spec fn stmts_ok(ss: Seq<Stmt>, pv: ISet<nat>) -> bool {
    forall|i: int| 0 <= i < ss.len() ==> stmt_ok(#[trigger] ss[i], pv)
}

pub proof fn lemma_sim_run(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, ss: Seq<Stmt>,
    chs: Seq<Ch>)
    requires rel(b, s, dw, dt, pv), failed(run(b, ss, chs)), stmts_ok(ss, pv), chs.len() == ss.len(),
    ensures exists|chs2: Seq<Ch>| chs2.len() == ss.len() && failed(#[trigger] run(s, ss, chs2)),
    decreases ss.len(),
{
    let st = ss[0];
    let ch = chs[0];
    let ch2 = adj(b.m, ch);
    assert(stmt_ok(ss[0], pv));
    lemma_sim_step(b, s, dw, dt, pv, st, ch);
    if failed(sstep(s, st, ch2)) {
        let chs2 = seq![ch2] + chs.drop_first();
        assert(chs2[0] == ch2);
        assert(failed(run(s, ss, chs2)));
    } else if failed(sstep(b, st, ch)) {
    } else {
        let b2 = sstep(b, st, ch)->Ok_0;
        let s2 = sstep(s, st, ch2)->Ok_0;
        let dw2 = dwn(b, s, dw, st, ch);
        let dt2 = dtn(b, s, dt, st, ch);
        assert(stmts_ok(ss.drop_first(), pv)) by {
            assert forall|i: int| 0 <= i < ss.drop_first().len() implies stmt_ok(
                #[trigger] ss.drop_first()[i], pv) by {
                assert(ss.drop_first()[i] == ss[i + 1]);
            }
        }
        lemma_sim_run(b2, s2, dw2, dt2, pv, ss.drop_first(), chs.drop_first());
        let rest = choose|chs2: Seq<Ch>| chs2.len() == ss.drop_first().len() && failed(
            #[trigger] run(s2, ss.drop_first(), chs2));
        let chs2 = seq![ch2] + rest;
        assert(chs2[0] == ch2);
        assert(chs2.drop_first() == rest);
        assert(failed(run(s, ss, chs2)));
    }
}

// =============================================================================================
// Part 4. Kani reports `W`'s violations only: a run that fails on `T` has a run that fails on
// `W` (swap the slots, or watch `T`'s tag in `W` alone)
// =============================================================================================

pub open spec fn prot_retag(st: Stmt) -> bool {
    st matches Stmt::Retag { g, .. } && g.is_protected
}

pub open spec fn swap_own(o: Own) -> Own {
    match o {
        Own::W => Own::T,
        Own::T => Own::W,
        Own::No => Own::No,
    }
}

pub open spec fn swap_p(p: SPtr) -> SPtr {
    match p {
        SPtr::Tag { w, t, own } => SPtr::Tag { w: t, t: w, own: swap_own(own) },
        SPtr::Unknown => SPtr::Unknown,
    }
}

pub open spec fn swap_m(m: SMon) -> SMon {
    SMon { w: m.t, t: m.w, tw: m.wt, wt: m.tw }
}

pub open spec fn swap_c(c: Cfg) -> Cfg {
    Cfg { m: swap_m(c.m), env: c.env.map_values(|p: SPtr| swap_p(p)) }
}

pub open spec fn swap_ch(st: Stmt, ch: Ch) -> Ch {
    if !prot_retag(st) {
        Ch::No
    } else {
        match ch {
            Ch::W => Ch::T,
            Ch::T => Ch::W,
            Ch::No => Ch::No,
        }
    }
}

pub open spec fn swap_chs(ss: Seq<Stmt>, chs: Seq<Ch>) -> Seq<Ch> {
    Seq::new(ss.len(), |i: int| swap_ch(ss[i], chs[i]))
}

/// The step fills `W` at a retag that is not protected (`T` could not hold its tag).
pub open spec fn fills_w_unprot(c: Cfg, st: Stmt, ch: Ch) -> bool {
    match st {
        Stmt::Retag { src, g, .. } => !new_is_cell(g) && get(c.env, src) is Tag && ch is W
            && c.m.w is None && !g.is_protected,
        Stmt::Keep { src, node, .. } => get(c.env, src) is Tag && ch is W && c.m.w is None
            && decl_ok(node),
        _ => false,
    }
}

pub proof fn lemma_swap_get(env: Map<nat, SPtr>, v: nat)
    ensures get(env.map_values(|p: SPtr| swap_p(p)), v) == swap_p(get(env, v)),
{
}

pub proof fn lemma_swap_insert(env: Map<nat, SPtr>, v: nat, p: SPtr)
    ensures
        env.insert(v, p).map_values(|q: SPtr| swap_p(q)) == env.map_values(|q: SPtr| swap_p(q)).insert(
            v, swap_p(p)),
{
    assert(env.insert(v, p).map_values(|q: SPtr| swap_p(q)) =~= env.map_values(|q: SPtr| swap_p(q)).insert(
        v, swap_p(p)));
}

pub proof fn lemma_swap_apply(m: SMon, kw: K, kt: K, wr: bool)
    ensures
        sapply(m, kw, kt, wr) is Ok ==> sapply(swap_m(m), kt, kw, wr) == SOut2::Ok(swap_m(sapply(m,
            kw, kt, wr)->Ok_0)),
        sapply(m, kw, kt, wr) is Ub ==> sapply(swap_m(m), kt, kw, wr) is Ub,
        sapply(m, kw, kt, wr) == SOut2::Ub(false) ==> sapply(swap_m(m), kt, kw, wr) == SOut2::Ub(
            true),
{
}

/// The swapped step: the same result, with the slots swapped.
pub open spec fn swap_ok(o: SOut, o2: SOut) -> bool {
    &&& o is Ok ==> o2 == SOut::Ok(swap_c(o->Ok_0))
    &&& o is Unsup ==> o2 is Unsup
    &&& o is Ub ==> o2 is Ub
    &&& o == SOut::Ub(false) ==> o2 == SOut::Ub(true)
}

/// A keep that fills no unprotected `W`: the swapped run makes no choice there and fills nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_swap_keep(c: Cfg, dst: nat, src: nat, node: WNode, ch: Ch)
    requires !fills_w_unprot(c, Stmt::Keep { dst, src, node }, ch),
    ensures swap_ok(sstep(c, Stmt::Keep { dst, src, node }, ch), sstep(swap_c(c), Stmt::Keep { dst,
        src, node }, swap_ch(Stmt::Keep { dst, src, node }, ch))),
{
    lemma_swap_get(c.env, src);
    if decl_ok(node) {
        if let SPtr::Tag { w, t, own } = get(c.env, src) {
            lemma_swap_insert(c.env, dst, SPtr::Tag { w, t, own: Own::No });
        } else {
            lemma_swap_insert(c.env, dst, SPtr::Unknown);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_swap_step(c: Cfg, st: Stmt, ch: Ch)
    requires !fills_w_unprot(c, st, ch),
    ensures swap_ok(sstep(c, st, ch), sstep(swap_c(c), st, swap_ch(st, ch))),
{
    let sc = swap_c(c);
    let sch = swap_ch(st, ch);
    match st {
        Stmt::Acc { v, wr } => {
            lemma_swap_get(c.env, v);
            if let SPtr::Tag { w, t, own } = get(c.env, v) {
                lemma_swap_apply(c.m, bk(w), bk(t), wr);
            }
        },
        Stmt::Retag { dst, src, g } => {
            lemma_swap_get(c.env, src);
            if let SPtr::Tag { w, t, own } = get(c.env, src) {
                lemma_swap_apply(c.m, bk(w), bk(t), false);
                let reads = g.covers && !new_is_cell(g);
                let m1 = if reads { sacc(c.m, w, t, false)->Ok_0 } else { c.m };
                if reads && sacc(c.m, w, t, false) is Ok || !reads {
                    if new_is_cell(g) {
                        lemma_swap_insert(c.env, dst, SPtr::Tag { w, t, own: Own::No });
                    } else {
                        let (m2, p) = sfill(m1, w, t, g, ch);
                        lemma_swap_insert(c.env, dst, p);
                        assert(sfill(swap_m(m1), t, w, g, sch) == (swap_m(m2), swap_p(p)));
                    }
                }
            } else {
                lemma_swap_insert(c.env, dst, SPtr::Unknown);
            }
        },
        Stmt::End { v } => {
            lemma_swap_get(c.env, v);
            match get(c.env, v) {
                SPtr::Tag { own: Own::W, .. } => {
                    if c.m.w is Some && s_end(c.m.w->Some_0) {
                        lemma_swap_apply(c.m, K::L, kt_of_w_end(c.m), s_end_write(c.m.w->Some_0));
                    }
                },
                SPtr::Tag { own: Own::T, .. } => {
                    if c.m.t is Some && s_end(c.m.t->Some_0) {
                        lemma_swap_apply(c.m, kw_of_t_end(c.m), K::L, s_end_write(c.m.t->Some_0));
                    }
                },
                _ => {},
            }
        },
        Stmt::Dealloc { v } => {
            lemma_swap_get(c.env, v);
            if let SPtr::Tag { w, t, own } = get(c.env, v) {
                lemma_swap_apply(c.m, bk(w), bk(t), true);
            }
        },
        Stmt::Copy { dst, src } => {
            lemma_swap_get(c.env, src);
            lemma_swap_insert(c.env, dst, get(c.env, src));
        },
        Stmt::Pass { dst, src } => {
            lemma_swap_get(c.env, src);
            lemma_swap_insert(c.env, dst, plain(get(c.env, src)));
        },
        Stmt::Forget { dst } => {
            lemma_swap_insert(c.env, dst, SPtr::Unknown);
        },
        Stmt::Root { dst } => {
            lemma_swap_insert(c.env, dst, SPtr::Tag { w: false, t: false, own: Own::No });
        },
        Stmt::Keep { dst, src, node } => lemma_swap_keep(c, dst, src, node, ch),
        _ => {},
    }
}

/// No step of the run fills `W` at an unprotected retag.
pub open spec fn all_nfu(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>) -> bool
    decreases ss.len(),
{
    ss.len() == 0 || (!fills_w_unprot(c, ss[0], chs[0]) && match sstep(c, ss[0], chs[0]) {
        SOut::Ok(c2) => all_nfu(c2, ss.drop_first(), chs.drop_first()),
        _ => true,
    })
}

pub proof fn lemma_swap_run(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires all_nfu(c, ss, chs), chs.len() == ss.len(),
    ensures swap_ok(run(c, ss, chs), run(swap_c(c), ss, swap_chs(ss, chs))),
    decreases ss.len(),
{
    if ss.len() > 0 {
        let sch = swap_chs(ss, chs);
        lemma_swap_step(c, ss[0], chs[0]);
        assert(sch[0] == swap_ch(ss[0], chs[0]));
        if let SOut::Ok(c2) = sstep(c, ss[0], chs[0]) {
            lemma_swap_run(c2, ss.drop_first(), chs.drop_first());
            assert(sch.drop_first() =~= swap_chs(ss.drop_first(), chs.drop_first()));
        }
    }
}

// The projection: `T`'s tag watched in `W`, nothing in `T`.

pub open spec fn proj_p(p: SPtr) -> SPtr {
    match p {
        SPtr::Tag { t, own, .. } => SPtr::Tag {
            w: t,
            t: false,
            own: if own is T { Own::W } else { Own::No },
        },
        SPtr::Unknown => SPtr::Unknown,
    }
}

pub open spec fn proj_m(m: SMon) -> SMon {
    SMon { w: m.t, t: None, tw: false, wt: false }
}

pub open spec fn proj_c(c: Cfg) -> Cfg {
    Cfg { m: proj_m(c.m), env: c.env.map_values(|p: SPtr| proj_p(p)) }
}

pub open spec fn proj_ch(st: Stmt, ch: Ch) -> Ch {
    if ch is T && prot_retag(st) { Ch::W } else { Ch::No }
}

pub open spec fn proj_chs(ss: Seq<Stmt>, chs: Seq<Ch>) -> Seq<Ch> {
    Seq::new(ss.len(), |i: int| proj_ch(ss[i], chs[i]))
}

/// The step ends the protector of `W`'s own reference with an access.
pub open spec fn w_end_acc(c: Cfg, st: Stmt) -> bool {
    match st {
        Stmt::End { v } => is_own_w(get(c.env, v)) && c.m.w is Some && s_end(c.m.w->Some_0),
        _ => false,
    }
}

pub proof fn lemma_proj_get(env: Map<nat, SPtr>, v: nat)
    ensures get(env.map_values(|p: SPtr| proj_p(p)), v) == proj_p(get(env, v)),
{
}

pub proof fn lemma_proj_insert(env: Map<nat, SPtr>, v: nat, p: SPtr)
    ensures
        env.insert(v, p).map_values(|q: SPtr| proj_p(q)) == env.map_values(|q: SPtr| proj_p(q)).insert(
            v, proj_p(p)),
{
    assert(env.insert(v, p).map_values(|q: SPtr| proj_p(q)) =~= env.map_values(|q: SPtr| proj_p(q)).insert(
        v, proj_p(p)));
}

pub open spec fn proj_ok(o: SOut, o2: SOut) -> bool {
    &&& o is Ok ==> o2 == SOut::Ok(proj_c(o->Ok_0))
    &&& o is Unsup ==> o2 is Unsup
    &&& o == SOut::Ub(false) ==> o2 == SOut::Ub(true)
}

pub proof fn lemma_proj_apply(m: SMon, kw: K, kt: K, wr: bool)
    ensures
        sapply(m, kw, kt, wr) is Ok ==> sapply(proj_m(m), kt, K::N, wr) == SOut2::Ok(proj_m(
            sapply(m, kw, kt, wr)->Ok_0)),
        sapply(m, kw, kt, wr) == SOut2::Ub(false) ==> sapply(proj_m(m), kt, K::N, wr) == SOut2::Ub(
            true),
{
}

pub proof fn lemma_proj_acc(m: SMon, w: bool, t: bool, wr: bool)
    ensures
        sacc(m, w, t, wr) is Ok ==> sacc(proj_m(m), t, false, wr) == SOut2::Ok(proj_m(sacc(m, w, t,
            wr)->Ok_0)),
        sacc(m, w, t, wr) == SOut2::Ub(false) ==> sacc(proj_m(m), t, false, wr) == SOut2::Ub(true),
{
    lemma_proj_apply(m, bk(w), bk(t), wr);
    assert(srej(None, bk(false), wr) == false);
}

#[verifier::spinoff_prover]
pub proof fn lemma_proj_step(c: Cfg, st: Stmt, ch: Ch)
    requires !w_end_acc(c, st),
    ensures proj_ok(sstep(c, st, ch), sstep(proj_c(c), st, proj_ch(st, ch))),
{
    let pc = proj_c(c);
    let pch = proj_ch(st, ch);
    match st {
        Stmt::Acc { v, wr } => {
            lemma_proj_get(c.env, v);
            if let SPtr::Tag { w, t, own } = get(c.env, v) {
                lemma_proj_acc(c.m, w, t, wr);
            }
        },
        Stmt::Retag { dst, src, g } => {
            lemma_proj_get(c.env, src);
            if let SPtr::Tag { w, t, own } = get(c.env, src) {
                lemma_proj_acc(c.m, w, t, false);
                let reads = g.covers && !new_is_cell(g);
                let m1 = if reads { sacc(c.m, w, t, false)->Ok_0 } else { c.m };
                if reads && sacc(c.m, w, t, false) is Ok || !reads {
                    if new_is_cell(g) {
                        lemma_proj_insert(c.env, dst, SPtr::Tag { w, t, own: Own::No });
                    } else {
                        let (m2, p) = sfill(m1, w, t, g, ch);
                        lemma_proj_insert(c.env, dst, p);
                        assert(sfill(proj_m(m1), t, false, g, pch) == (proj_m(m2), proj_p(p)));
                    }
                }
            } else {
                lemma_proj_insert(c.env, dst, SPtr::Unknown);
            }
        },
        Stmt::End { v } => {
            lemma_proj_get(c.env, v);
            match get(c.env, v) {
                SPtr::Tag { own: Own::T, .. } => {
                    if c.m.t is Some && s_end(c.m.t->Some_0) {
                        lemma_proj_apply(c.m, kw_of_t_end(c.m), K::L, s_end_write(c.m.t->Some_0));
                        assert(kt_of_w_end(proj_m(c.m)) == K::F);
                    }
                },
                _ => {},
            }
        },
        Stmt::Dealloc { v } => {
            lemma_proj_get(c.env, v);
            if let SPtr::Tag { w, t, own } = get(c.env, v) {
                lemma_proj_acc(c.m, w, t, true);
            }
        },
        Stmt::Copy { dst, src } => {
            lemma_proj_get(c.env, src);
            lemma_proj_insert(c.env, dst, get(c.env, src));
        },
        Stmt::Pass { dst, src } => {
            lemma_proj_get(c.env, src);
            lemma_proj_insert(c.env, dst, plain(get(c.env, src)));
            assert(proj_p(plain(get(c.env, src))) == plain(proj_p(get(c.env, src))));
        },
        Stmt::Forget { dst } => {
            lemma_proj_insert(c.env, dst, SPtr::Unknown);
        },
        Stmt::Root { dst } => {
            lemma_proj_insert(c.env, dst, SPtr::Tag { w: false, t: false, own: Own::No });
        },
        Stmt::Keep { dst, src, node } => {
            // The projection drops `W`: its run fills nothing at a keep.
            lemma_proj_get(c.env, src);
            if decl_ok(node) {
                if let SPtr::Tag { w, t, own } = get(c.env, src) {
                    if ch is W && c.m.w is None {
                        lemma_proj_insert(c.env, dst, SPtr::Tag { w: true, t, own: Own::No });
                    } else {
                        lemma_proj_insert(c.env, dst, SPtr::Tag { w, t, own: Own::No });
                    }
                } else {
                    lemma_proj_insert(c.env, dst, SPtr::Unknown);
                }
            }
        },
        _ => {},
    }
}

/// No step of the run ends `W`'s protector with an access.
pub open spec fn all_nwe(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>) -> bool
    decreases ss.len(),
{
    ss.len() == 0 || (!w_end_acc(c, ss[0]) && match sstep(c, ss[0], chs[0]) {
        SOut::Ok(c2) => all_nwe(c2, ss.drop_first(), chs.drop_first()),
        _ => true,
    })
}

pub proof fn lemma_proj_run(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires all_nwe(c, ss, chs), chs.len() == ss.len(),
    ensures proj_ok(run(c, ss, chs), run(proj_c(c), ss, proj_chs(ss, chs))),
    decreases ss.len(),
{
    if ss.len() > 0 {
        let pch = proj_chs(ss, chs);
        lemma_proj_step(c, ss[0], chs[0]);
        assert(pch[0] == proj_ch(ss[0], chs[0]));
        if let SOut::Ok(c2) = sstep(c, ss[0], chs[0]) {
            lemma_proj_run(c2, ss.drop_first(), chs.drop_first());
            assert(pch.drop_first() =~= proj_chs(ss.drop_first(), chs.drop_first()));
        }
    }
}

/// `W` free or unprotected stays so, except at a step that fills it at a protected retag.
pub open spec fn w_unprot(c: Cfg) -> bool {
    c.m.w is None || !c.m.w->Some_0.protected
}

pub proof fn lemma_w_unprot_step(c: Cfg, st: Stmt, ch: Ch)
    requires
        sstep(c, st, ch) is Ok,
        w_unprot(c),
        !(c.m.w is None && ch is W && prot_retag(st)),
    ensures w_unprot(sstep(c, st, ch)->Ok_0),
{
    match st {
        Stmt::Retag { dst, src, g } => {
            if let SPtr::Tag { w, t, own } = get(c.env, src) {
                let reads = g.covers && !new_is_cell(g);
                if reads {
                    lemma_proj_acc(c.m, w, t, false);
                }
            }
        },
        _ => {},
    }
}

/// A run with a step that fills `W` at an unprotected retag never ends `W`'s protector with an
/// access: before that step `W` is free, after it `W` is never protected.
pub proof fn lemma_nfu_nwe(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires !all_nfu(c, ss, chs), c.m.w is None,
    ensures all_nwe(c, ss, chs),
    decreases ss.len(),
{
    if ss.len() > 0 {
        if fills_w_unprot(c, ss[0], chs[0]) {
            if let SOut::Ok(c2) = sstep(c, ss[0], chs[0]) {
                lemma_unprot_nwe(c2, ss.drop_first(), chs.drop_first());
            }
        } else if let SOut::Ok(c2) = sstep(c, ss[0], chs[0]) {
            if c2.m.w is Some {
                // Only a fill at an unprotected retag gives `W` here: a protected fill would have
                // made every later step keep `W` filled, and no step after could fill it.
                lemma_fill_unique(c2, ss.drop_first(), chs.drop_first());
                assert(false);
            }
            lemma_nfu_nwe(c2, ss.drop_first(), chs.drop_first());
        }
    }
}

/// With `W` filled, no step fills it.
pub proof fn lemma_fill_unique(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires c.m.w is Some,
    ensures all_nfu(c, ss, chs),
    decreases ss.len(),
{
    if ss.len() > 0 {
        if let SOut::Ok(c2) = sstep(c, ss[0], chs[0]) {
            lemma_w_filled_step(c, ss[0], chs[0]);
            lemma_fill_unique(c2, ss.drop_first(), chs.drop_first());
        }
    }
}

pub proof fn lemma_w_filled_step(c: Cfg, st: Stmt, ch: Ch)
    requires c.m.w is Some, sstep(c, st, ch) is Ok,
    ensures sstep(c, st, ch)->Ok_0.m.w is Some,
{
    match st {
        Stmt::Retag { dst, src, g } => {
            if let SPtr::Tag { w, t, own } = get(c.env, src) {
                let reads = g.covers && !new_is_cell(g);
                if reads {
                    lemma_proj_acc(c.m, w, t, false);
                }
            }
        },
        _ => {},
    }
}

/// With `W` free or unprotected and no step filling it at a protected retag, no step ends its
/// protector with an access.
pub proof fn lemma_unprot_nwe(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires w_unprot(c), c.m.w is Some,
    ensures all_nwe(c, ss, chs),
    decreases ss.len(),
{
    if ss.len() > 0 {
        if let SOut::Ok(c2) = sstep(c, ss[0], chs[0]) {
            lemma_w_unprot_step(c, ss[0], chs[0]);
            lemma_w_filled_step(c, ss[0], chs[0]);
            lemma_unprot_nwe(c2, ss.drop_first(), chs.drop_first());
        }
    }
}

/// A run that fails on `T` alone has a run that fails on `W`: the slots swapped, or `T`'s tag
/// watched in `W` alone.
pub proof fn lemma_w_witness(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires run(c, ss, chs) == SOut::Ub(false), chs.len() == ss.len(),
    ensures
        run(swap_c(c), ss, swap_chs(ss, chs)) == SOut::Ub(true) || run(proj_c(c), ss, proj_chs(ss,
            chs)) == SOut::Ub(true),
        !all_nfu(c, ss, chs) ==> (c.m.w is None && run(proj_c(c), ss, proj_chs(ss, chs))
            == SOut::Ub(true)),
{
    if all_nfu(c, ss, chs) {
        lemma_swap_run(c, ss, chs);
    } else {
        if c.m.w is Some {
            lemma_fill_unique(c, ss, chs);
        }
        lemma_nfu_nwe(c, ss, chs);
        lemma_proj_run(c, ss, chs);
    }
}

// =============================================================================================
// Part 5. The call: the proof's obligation, and the stub at the placement the proof covered
// =============================================================================================

/// How an argument reaches the tracked byte: its pointer is into another object (no event
/// here; its tag local holds no tag of this byte's object), it is passed as a raw pointer (raw
/// pointers, `NonNull`, `&mut T` and `Box<T>` with `T: !Unpin`, which Miri does not retag), or
/// it is retagged at the function's entry (references and `Box`es; `g.is_protected`).
pub enum Entry {
    Out,
    Raw,
    Ref(Retag),
}

/// A call of a function with a footprint, as one tracked byte sees it. `cv[i]`: the caller's
/// variable of argument `i`; `av[i]`: the callee's (the tag local of its entry, which its
/// protector end goes through); `fp`: the footprint's items that cover the byte, in order
/// (argument, write, deallocation: a `frees` item is a write); conditions and ranges are
/// evaluated before, from the arguments' values,
/// with no event; `ends`: the arguments whose protectors end at the return, in order; `outs`:
/// every variable the body writes (its result and the memory it modifies, which the stub
/// havocs and whose tags it forgets).
pub struct Call {
    pub cv: Seq<nat>,
    pub av: Seq<nat>,
    pub entry: Seq<Entry>,
    pub fp: Seq<(nat, bool, bool)>,
    pub ends: Seq<nat>,
    pub outs: Seq<nat>,
}

pub open spec fn entry_stmt(k: Call, i: int) -> Stmt {
    match k.entry[i] {
        Entry::Out => Stmt::Forget { dst: k.av[i] },
        Entry::Raw => Stmt::Pass { dst: k.av[i], src: k.cv[i] },
        Entry::Ref(g) => Stmt::Retag { dst: k.av[i], src: k.cv[i], g },
    }
}

/// The function's entry: the arguments' tags, and the entry retags.
pub open spec fn seg_e(k: Call) -> Seq<Stmt> {
    Seq::new(k.cv.len(), |i: int| entry_stmt(k, i))
}

/// The footprint's items (the stub's replay): accesses, and deallocations (`frees`: a write
/// over the whole allocation, then the strong protectors' check).
pub open spec fn seg_a(k: Call) -> Seq<Stmt> {
    Seq::new(k.fp.len(), |j: int| if k.fp[j].2 { Stmt::Dealloc { v: k.av[k.fp[j].0 as int] } } else {
        Stmt::Acc { v: k.av[k.fp[j].0 as int], wr: k.fp[j].1 } })
}

/// The stub's value havoc: every variable the body would write is unknown.
pub open spec fn seg_f(k: Call) -> Seq<Stmt> {
    Seq::new(k.outs.len(), |j: int| Stmt::Forget { dst: k.outs[j] })
}

/// The function's return: the protector ends, then its tag locals are gone.
pub open spec fn seg_p(k: Call) -> Seq<Stmt> {
    Seq::new(k.ends.len(), |j: int| Stmt::End { v: k.av[k.ends[j] as int] }) + Seq::new(
        k.av.len(),
        |i: int| Stmt::Forget { dst: k.av[i] },
    )
}

/// No footprint item at the byte is a deallocation (`frees`).
pub open spec fn no_frees(k: Call) -> bool {
    forall|j: int| 0 <= j < k.fp.len() ==> !(#[trigger] k.fp[j]).2
}

/// The call with the body, and with the stub.
pub open spec fn call_body(k: Call, body: Seq<Stmt>) -> Seq<Stmt> {
    seg_e(k) + body + seg_p(k)
}

pub open spec fn call_stub(k: Call) -> Seq<Stmt> {
    seg_e(k) + seg_a(k) + seg_f(k) + seg_p(k)
}

/// The variables a statement reads and writes.
pub open spec fn st_reads(st: Stmt, v: nat) -> bool {
    match st {
        Stmt::Acc { v: x, .. } => x == v,
        Stmt::Retag { src, .. } => src == v,
        Stmt::Keep { src, .. } => src == v,
        Stmt::End { v: x } => x == v,
        Stmt::Dealloc { v: x } => x == v,
        Stmt::Copy { src, .. } => src == v,
        Stmt::Pass { src, .. } => src == v,
        _ => false,
    }
}

pub open spec fn st_writes(st: Stmt, v: nat) -> bool {
    match st {
        Stmt::Retag { dst, .. } => dst == v,
        Stmt::Keep { dst, .. } => dst == v,
        Stmt::Copy { dst, .. } => dst == v,
        Stmt::Pass { dst, .. } => dst == v,
        Stmt::Forget { dst } => dst == v,
        Stmt::Root { dst } => dst == v,
        _ => false,
    }
}

pub open spec fn st_mentions(st: Stmt, v: nat) -> bool {
    st_reads(st, v) || st_writes(st, v)
}

/// The shape of a call: the callee's tag locals are its own, the body writes only `outs`
/// (never the tag locals), names the caller's argument variables only in raw copies (`Pass`),
/// never copying one's own reference or ending a protector through one (`cv_ok`), and the
/// protector variables of the
/// caller are neither `outs` nor tag locals of the callee.
pub open spec fn call_wf(k: Call, body: Seq<Stmt>, pv: ISet<nat>) -> bool {
    &&& k.av.len() == k.cv.len() && k.entry.len() == k.cv.len()
    &&& forall|j: int| 0 <= j < k.fp.len() ==> (#[trigger] k.fp[j]).0 < k.cv.len()
    &&& forall|j: int| 0 <= j < k.fp.len() ==> ((#[trigger] k.fp[j]).2 ==> k.fp[j].1)
    &&& forall|j: int| 0 <= j < k.ends.len() ==> (#[trigger] k.ends[j]) < k.cv.len()
    &&& forall|i: int, j: int| 0 <= i < j < k.av.len() ==> k.av[i] != k.av[j]
    &&& forall|i: int, j: int| 0 <= i < k.av.len() && 0 <= j < k.cv.len() ==> k.av[i] != k.cv[j]
    &&& forall|i: int, j: int| 0 <= i < k.av.len() && 0 <= j < k.outs.len() ==> k.av[i]
        != k.outs[j]
    &&& forall|i: int| 0 <= i < k.av.len() ==> !pv.contains(#[trigger] k.av[i])
    &&& forall|j: int| 0 <= j < k.outs.len() ==> !pv.contains(#[trigger] k.outs[j])
    &&& forall|i: int| 0 <= i < k.cv.len() ==> ((#[trigger] k.entry[i]) matches Entry::Ref(g)
        ==> g.is_protected)
    &&& forall|n: int, v: nat| 0 <= n < body.len() && #[trigger] st_writes(body[n], v) ==> exists|
        j: int| 0 <= j < k.outs.len() && k.outs[j] == v
    &&& forall|n: int| 0 <= n < body.len() ==> #[trigger] cv_ok(k, body[n])
}

/// The body as the proof checks it at a byte that existed when the function was called: a
/// deallocation of it, and an exposure, are undecided there. At a byte of memory the
/// body allocated (`fresh`), deallocation is checked as usual. A call through a function
/// pointer, a `dyn` method or the drop of a trait object is undecided everywhere in the proof
/// (the callee is the harness's choice, and a caller's may differ).
pub open spec fn pstmt(st: Stmt, fresh: bool) -> Stmt {
    match st {
        Stmt::Dealloc { .. } => if fresh { st } else { Stmt::Wild },
        Stmt::Expose { .. } => Stmt::Wild,
        Stmt::Indirect => Stmt::Wild,
        _ => st,
    }
}

pub open spec fn pbody(body: Seq<Stmt>, fresh: bool) -> Seq<Stmt> {
    Seq::new(body.len(), |n: int| pstmt(body[n], fresh))
}

/// The proof's end check (`watched_dom_slots(sim, state, m1.chosen)`): every slot filled at the
/// snapshot is, after the footprint's accesses, at or below where the body leaves it.
pub open spec fn endcheck(m1: SMon, sim: SMon, m2: SMon) -> bool {
    &&& m1.w is Some ==> dom(sim.w->Some_0, m2.w->Some_0)
    &&& m1.t is Some ==> dom(sim.t->Some_0, m2.t->Some_0)
}

/// A tag that is no slot's own reference.
pub open spec fn plain_tag(p: SPtr) -> bool {
    p matches SPtr::Tag { own, .. } && own is No
}

/// No choice: for segments without retags.
pub open spec fn nos(n: nat) -> Seq<Ch> {
    Seq::new(n, |i: int| Ch::No)
}

/// The most general caller (`watched_fp_havoc`, `watched_fp_havoc_tag`): any slots with nodes a
/// run reaches, related in any way; at memory the body allocates, no slot (no retag of that
/// memory precedes the call). The argument pointers are tags of the allocation's tree with any
/// consistent bits, no slot's own reference.
pub open spec fn havoc_ok(k: Call, c: Cfg, fresh: bool) -> bool {
    &&& mon_ok(c.m)
    &&& anc_inv(c.m)
    &&& env_ok(c.m, c.env)
    &&& fresh ==> (c.m.w is None && c.m.t is None)
    &&& forall|i: int| 0 <= i < k.cv.len() ==> (#[trigger] k.entry[i] is Out || plain_tag(get(
        c.env, k.cv[i])))
}

/// One instance of the proof, as Kani runs it: the entry
/// retags in assume mode (a violation there prunes the instance; an undecided one fails), the
/// footprint simulated from the snapshot (a violation of any slot prunes the instance:
/// `watched_fp_violation`; an undecided one fails), the body with `W`'s checks, the end check.
/// A violation of `T` alone in the body carries no obligation here: Kani does not report it
/// (Part 4 turns it into one of `W` in another instance).
pub open spec fn proof_inst_ok(k: Call, body: Seq<Stmt>, fresh: bool, c0: Cfg, che: Seq<Ch>,
    chb: Seq<Ch>) -> bool {
    match run(c0, seg_e(k), che) {
        SOut::Unsup => false,
        SOut::Ub(_) => true,
        SOut::Ok(c1) => match run(c1, seg_a(k), nos(k.fp.len())) {
            SOut::Unsup => false,
            SOut::Ub(_) => true,
            SOut::Ok(cs1) => match run(c1, pbody(body, fresh), chb) {
                SOut::Unsup => false,
                SOut::Ub(w) => !w,
                SOut::Ok(c2) => endcheck(c1.m, cs1.m, c2.m),
            },
        },
    }
}

/// The proof of the footprint passed at this byte.
pub open spec fn proof_ok(k: Call, body: Seq<Stmt>, fresh: bool) -> bool {
    forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>|
        havoc_ok(k, c0, fresh) && che.len() == k.cv.len() && chb.len() == body.len() ==> #[trigger] proof_inst_ok(
            k, body, fresh, c0, che, chb)
}

/// Protectors created by the body end before it returns: a slot the body fills is not
/// protected when it returns.
pub open spec fn body_unprot(body: Seq<Stmt>) -> bool {
    forall|c: Cfg, chs: Seq<Ch>| cinv(c) && chs.len() == body.len() && #[trigger] run(c, body, chs)
        is Ok ==> ({
        let c2 = run(c, body, chs)->Ok_0;
        &&& (c.m.w is None && c2.m.w is Some) ==> !c2.m.w->Some_0.protected
        &&& (c.m.t is None && c2.m.t is Some) ==> !c2.m.t->Some_0.protected
    })
}

// ---------------------------------------------------------------------------------------------
// Runs: what they do not touch
// ---------------------------------------------------------------------------------------------

pub open spec fn writes_in(ss: Seq<Stmt>, v: nat) -> bool {
    exists|n: int| 0 <= n < ss.len() && #[trigger] st_writes(ss[n], v)
}

/// A step leaves every variable it does not write.
pub proof fn lemma_step_frame(c: Cfg, st: Stmt, ch: Ch, v: nat)
    requires sstep(c, st, ch) is Ok, !st_writes(st, v),
    ensures get(sstep(c, st, ch)->Ok_0.env, v) == get(c.env, v),
{
}

/// A step keeps the slots filled, and the relation of two filled slots.
pub proof fn lemma_step_slots(c: Cfg, st: Stmt, ch: Ch)
    requires sstep(c, st, ch) is Ok,
    ensures
        c.m.w is Some ==> sstep(c, st, ch)->Ok_0.m.w is Some,
        c.m.t is Some ==> sstep(c, st, ch)->Ok_0.m.t is Some,
        (c.m.w is Some && c.m.t is Some) ==> (sstep(c, st, ch)->Ok_0.m.tw == c.m.tw && sstep(c, st,
            ch)->Ok_0.m.wt == c.m.wt),
{
    match st {
        Stmt::Retag { dst, src, g } => {
            if let SPtr::Tag { w, t, own } = get(c.env, src) {
                if g.covers && !new_is_cell(g) {
                    lemma_proj_acc(c.m, w, t, false);
                }
            }
        },
        _ => {},
    }
}

pub proof fn lemma_run_frame(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>, v: nat)
    requires run(c, ss, chs) is Ok, !writes_in(ss, v),
    ensures
        get(run(c, ss, chs)->Ok_0.env, v) == get(c.env, v),
    decreases ss.len(),
{
    if ss.len() > 0 {
        assert(!st_writes(ss[0], v));
        lemma_step_frame(c, ss[0], chs[0], v);
        assert(!writes_in(ss.drop_first(), v)) by {
            if writes_in(ss.drop_first(), v) {
                let n = choose|n: int| 0 <= n < ss.drop_first().len() && #[trigger] st_writes(
                    ss.drop_first()[n], v);
                assert(st_writes(ss[n + 1], v));
            }
        }
        lemma_run_frame(sstep(c, ss[0], chs[0])->Ok_0, ss.drop_first(), chs.drop_first(), v);
    }
}

pub proof fn lemma_run_slots(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires run(c, ss, chs) is Ok,
    ensures ({
        let c2 = run(c, ss, chs)->Ok_0;
        &&& c.m.w is Some ==> c2.m.w is Some
        &&& c.m.t is Some ==> c2.m.t is Some
        &&& (c.m.w is Some && c.m.t is Some) ==> (c2.m.tw == c.m.tw && c2.m.wt == c.m.wt)
    }),
    decreases ss.len(),
{
    if ss.len() > 0 {
        lemma_step_slots(c, ss[0], chs[0]);
        lemma_run_slots(sstep(c, ss[0], chs[0])->Ok_0, ss.drop_first(), chs.drop_first());
    }
}

/// A run with no retag fills no slot.
pub open spec fn no_retag(ss: Seq<Stmt>) -> bool {
    forall|n: int| 0 <= n < ss.len() ==> !(#[trigger] ss[n] is Retag) && !(ss[n] is Keep)
}

pub proof fn lemma_run_noretag(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>, chs2: Seq<Ch>)
    requires no_retag(ss),
    ensures
        run(c, ss, chs) == run(c, ss, chs2),
        run(c, ss, chs) is Ok ==> (run(c, ss, chs)->Ok_0.m.w is Some == c.m.w is Some
            && run(c, ss, chs)->Ok_0.m.t is Some == c.m.t is Some),
    decreases ss.len(),
{
    if ss.len() > 0 {
        assert(!(ss[0] is Retag));
        assert(no_retag(ss.drop_first())) by {
            assert forall|n: int| 0 <= n < ss.drop_first().len() implies !(
                #[trigger] ss.drop_first()[n] is Retag) by {
                assert(ss.drop_first()[n] == ss[n + 1]);
            }
        }
        assert(sstep(c, ss[0], chs[0]) == sstep(c, ss[0], chs2[0]));
        if let SOut::Ok(c2) = sstep(c, ss[0], chs[0]) {
            assert(c2.m.w is Some == c.m.w is Some && c2.m.t is Some == c.m.t is Some);
            lemma_run_noretag(c2, ss.drop_first(), chs.drop_first(), chs2.drop_first());
        }
    }
}

/// The proof's body is the body, as long as its run is not undecided.
pub proof fn lemma_pbody(c: Cfg, body: Seq<Stmt>, fresh: bool, chs: Seq<Ch>)
    requires !(run(c, pbody(body, fresh), chs) is Unsup),
    ensures run(c, body, chs) == run(c, pbody(body, fresh), chs),
    decreases body.len(),
{
    if body.len() > 0 {
        let pb = pbody(body, fresh);
        assert(pb[0] == pstmt(body[0], fresh));
        assert(pb.drop_first() =~= pbody(body.drop_first(), fresh));
        if pstmt(body[0], fresh) != body[0] {
            assert(pb[0] is Wild);
        } else if let SOut::Ok(c2) = sstep(c, body[0], chs[0]) {
            lemma_pbody(c2, body.drop_first(), fresh, chs.drop_first());
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The caller's own references in the argument variables do not matter to the call
// ---------------------------------------------------------------------------------------------

pub open spec fn is_cv(k: Call, v: nat) -> bool {
    exists|i: int| 0 <= i < k.cv.len() && k.cv[i] == v
}

/// Equal, except that the caller's argument variables may differ in being an own reference.
pub open spec fn eq_up(k: Call, e1: Map<nat, SPtr>, e2: Map<nat, SPtr>) -> bool {
    forall|v: nat| #[trigger] get(e1, v) == get(e2, v) || (is_cv(k, v) && plain(get(e1, v)) == plain(
        get(e2, v)))
}

/// A statement that uses no argument variable's own reference: it neither copies one nor ends
/// its protector.
pub open spec fn cv_ok(k: Call, st: Stmt) -> bool {
    &&& (st matches Stmt::Copy { src, .. } ==> !is_cv(k, src))
    &&& (st matches Stmt::End { v } ==> !is_cv(k, v))
}

pub proof fn lemma_up_insert(k: Call, e1: Map<nat, SPtr>, e2: Map<nat, SPtr>, v: nat, p: SPtr)
    requires eq_up(k, e1, e2),
    ensures eq_up(k, e1.insert(v, p), e2.insert(v, p)),
{
    assert forall|x: nat| #[trigger] get(e1.insert(v, p), x) == get(e2.insert(v, p), x) || (is_cv(k,
        x) && plain(get(e1.insert(v, p), x)) == plain(get(e2.insert(v, p), x))) by {
        if x != v {
            assert(get(e1, x) == get(e2, x) || (is_cv(k, x) && plain(get(e1, x)) == plain(get(e2,
                x))));
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_up_step(k: Call, c1: Cfg, c2: Cfg, st: Stmt, ch: Ch)
    requires c1.m == c2.m, eq_up(k, c1.env, c2.env), cv_ok(k, st),
    ensures
        sstep(c1, st, ch) is Ok == sstep(c2, st, ch) is Ok,
        !(sstep(c1, st, ch) is Ok) ==> sstep(c1, st, ch) == sstep(c2, st, ch),
        sstep(c1, st, ch) is Ok ==> (sstep(c1, st, ch)->Ok_0.m == sstep(c2, st, ch)->Ok_0.m && eq_up(
            k, sstep(c1, st, ch)->Ok_0.env, sstep(c2, st, ch)->Ok_0.env)),
{
    match st {
        Stmt::Acc { v, wr } => {
            assert(get(c1.env, v) == get(c2.env, v) || plain(get(c1.env, v)) == plain(get(c2.env,
                v)));
        },
        Stmt::Retag { dst, src, g } => {
            assert(get(c1.env, src) == get(c2.env, src) || plain(get(c1.env, src)) == plain(get(
                c2.env, src)));
            if let SPtr::Tag { w, t, own } = get(c1.env, src) {
                let reads = g.covers && !new_is_cell(g);
                let m1 = if reads { sacc(c1.m, w, t, false)->Ok_0 } else { c1.m };
                if new_is_cell(g) {
                    lemma_up_insert(k, c1.env, c2.env, dst, SPtr::Tag { w, t, own: Own::No });
                } else {
                    let (m2, p) = sfill(m1, w, t, g, ch);
                    lemma_up_insert(k, c1.env, c2.env, dst, p);
                }
            } else {
                lemma_up_insert(k, c1.env, c2.env, dst, SPtr::Unknown);
            }
        },
        Stmt::End { v } => {
            assert(get(c1.env, v) == get(c2.env, v));
        },
        Stmt::Keep { dst, src, node } => {
            assert(get(c1.env, src) == get(c2.env, src) || plain(get(c1.env, src)) == plain(get(
                c2.env, src)));
            if decl_ok(node) {
                if let SPtr::Tag { w, t, own } = get(c1.env, src) {
                    if ch is W && c1.m.w is None {
                        lemma_up_insert(k, c1.env, c2.env, dst, SPtr::Tag { w: true, t, own: Own::No });
                    } else {
                        lemma_up_insert(k, c1.env, c2.env, dst, SPtr::Tag { w, t, own: Own::No });
                    }
                } else {
                    lemma_up_insert(k, c1.env, c2.env, dst, SPtr::Unknown);
                }
            }
        },
        Stmt::Dealloc { v } => {
            assert(get(c1.env, v) == get(c2.env, v) || plain(get(c1.env, v)) == plain(get(c2.env,
                v)));
        },
        Stmt::Copy { dst, src } => {
            assert(get(c1.env, src) == get(c2.env, src));
            lemma_up_insert(k, c1.env, c2.env, dst, get(c1.env, src));
        },
        Stmt::Pass { dst, src } => {
            assert(plain(get(c1.env, src)) == plain(get(c2.env, src)));
            lemma_up_insert(k, c1.env, c2.env, dst, plain(get(c1.env, src)));
        },
        Stmt::Forget { dst } => {
            lemma_up_insert(k, c1.env, c2.env, dst, SPtr::Unknown);
        },
        Stmt::Root { dst } => {
            lemma_up_insert(k, c1.env, c2.env, dst, SPtr::Tag { w: false, t: false, own: Own::No });
        },
        _ => {},
    }
}

pub open spec fn cvs_ok(k: Call, ss: Seq<Stmt>) -> bool {
    forall|n: int| 0 <= n < ss.len() ==> cv_ok(k, #[trigger] ss[n])
}

pub proof fn lemma_up_run(k: Call, c1: Cfg, c2: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires c1.m == c2.m, eq_up(k, c1.env, c2.env), cvs_ok(k, ss),
    ensures
        run(c1, ss, chs) is Ok == run(c2, ss, chs) is Ok,
        !(run(c1, ss, chs) is Ok) ==> run(c1, ss, chs) == run(c2, ss, chs),
        run(c1, ss, chs) is Ok ==> (run(c1, ss, chs)->Ok_0.m == run(c2, ss, chs)->Ok_0.m && eq_up(
            k, run(c1, ss, chs)->Ok_0.env, run(c2, ss, chs)->Ok_0.env)),
    decreases ss.len(),
{
    if ss.len() > 0 {
        assert(cv_ok(k, ss[0]));
        lemma_up_step(k, c1, c2, ss[0], chs[0]);
        if let SOut::Ok(d1) = sstep(c1, ss[0], chs[0]) {
            let d2 = sstep(c2, ss[0], chs[0])->Ok_0;
            assert(cvs_ok(k, ss.drop_first())) by {
                assert forall|n: int| 0 <= n < ss.drop_first().len() implies cv_ok(k,
                    #[trigger] ss.drop_first()[n]) by {
                    assert(ss.drop_first()[n] == ss[n + 1]);
                }
            }
            lemma_up_run(k, d1, d2, ss.drop_first(), chs.drop_first());
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The proof's obligation for the body, in every instance
// ---------------------------------------------------------------------------------------------

pub proof fn lemma_all_nfu_prot(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires forall|n: int| 0 <= n < ss.len() ==> ((#[trigger] ss[n]) matches Stmt::Retag { g, .. }
        ==> g.is_protected) && !(ss[n] is Keep),
    ensures all_nfu(c, ss, chs),
    decreases ss.len(),
{
    if ss.len() > 0 {
        assert(ss[0] matches Stmt::Retag { g, .. } ==> g.is_protected);
        assert(!(ss[0] is Keep));
        if let SOut::Ok(c2) = sstep(c, ss[0], chs[0]) {
            assert forall|n: int| 0 <= n < ss.drop_first().len() implies ((
                #[trigger] ss.drop_first()[n]) matches Stmt::Retag { g, .. } ==> g.is_protected)
                && !(ss.drop_first()[n] is Keep) by {
                assert(ss.drop_first()[n] == ss[n + 1]);
            }
            lemma_all_nfu_prot(c2, ss.drop_first(), chs.drop_first());
        }
    }
}

pub proof fn lemma_all_nwe_noend(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires forall|n: int| 0 <= n < ss.len() ==> !(#[trigger] ss[n] is End),
    ensures all_nwe(c, ss, chs),
    decreases ss.len(),
{
    if ss.len() > 0 {
        assert(!(ss[0] is End));
        if let SOut::Ok(c2) = sstep(c, ss[0], chs[0]) {
            assert forall|n: int| 0 <= n < ss.drop_first().len() implies !(
                #[trigger] ss.drop_first()[n] is End) by {
                assert(ss.drop_first()[n] == ss[n + 1]);
            }
            lemma_all_nwe_noend(c2, ss.drop_first(), chs.drop_first());
        }
    }
}

pub proof fn lemma_havoc_swap(k: Call, c: Cfg, fresh: bool)
    requires havoc_ok(k, c, fresh),
    ensures havoc_ok(k, swap_c(c), fresh),
{
    let sc = swap_c(c);
    assert forall|v: nat| sc.env.dom().contains(v) implies ptr_ok(sc.m, #[trigger] sc.env[v]) by {
        assert(ptr_ok(c.m, c.env[v]));
    }
    assert forall|i: int| 0 <= i < k.cv.len() implies (#[trigger] k.entry[i] is Out || plain_tag(
        get(sc.env, k.cv[i]))) by {
        lemma_swap_get(c.env, k.cv[i]);
    }
}

pub proof fn lemma_havoc_proj(k: Call, c: Cfg, fresh: bool)
    requires havoc_ok(k, c, fresh),
    ensures havoc_ok(k, proj_c(c), fresh),
{
    let pc = proj_c(c);
    assert forall|v: nat| pc.env.dom().contains(v) implies ptr_ok(pc.m, #[trigger] pc.env[v]) by {
        assert(ptr_ok(c.m, c.env[v]));
    }
    assert forall|i: int| 0 <= i < k.cv.len() implies (#[trigger] k.entry[i] is Out || plain_tag(
        get(pc.env, k.cv[i]))) by {
        lemma_proj_get(c.env, k.cv[i]);
    }
}

pub proof fn lemma_seg_e_prot(k: Call, pv: ISet<nat>, body: Seq<Stmt>)
    requires call_wf(k, body, pv),
    ensures
        forall|n: int| 0 <= n < seg_e(k).len() ==> ((#[trigger] seg_e(k)[n]) matches Stmt::Retag {
            g,
            ..
        } ==> g.is_protected),
        forall|n: int| 0 <= n < seg_e(k).len() ==> !(#[trigger] seg_e(k)[n] is End),
        forall|n: int| 0 <= n < seg_e(k).len() ==> !(#[trigger] seg_e(k)[n] is Keep),
{
    assert forall|n: int| 0 <= n < seg_e(k).len() implies ((#[trigger] seg_e(k)[n]) matches Stmt::Retag {
        g,
        ..
    } ==> g.is_protected) by {
        assert(seg_e(k)[n] == entry_stmt(k, n));
        assert(k.entry[n] matches Entry::Ref(g) ==> g.is_protected);
    }
    assert forall|n: int| 0 <= n < seg_e(k).len() implies !(#[trigger] seg_e(k)[n] is Keep) by {
        assert(seg_e(k)[n] == entry_stmt(k, n));
    }
}

pub proof fn lemma_seg_a_plain(k: Call)
    ensures
        no_retag(seg_a(k)),
        forall|n: int| 0 <= n < seg_a(k).len() ==> !(#[trigger] seg_a(k)[n] is End),
        forall|n: int| 0 <= n < seg_a(k).len() ==> ((#[trigger] seg_a(k)[n]) matches Stmt::Retag {
            g,
            ..
        } ==> g.is_protected),
        forall|n: int| 0 <= n < seg_a(k).len() ==> !(#[trigger] seg_a(k)[n] is Keep),
{
}

/// The obligation gives, at every instance where the entry and the footprint are allowed: the
/// body's run has no violation of either slot and is not undecided, and the end check holds.
pub proof fn lemma_obligation_body(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, c0: Cfg,
    che: Seq<Ch>, chb: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok(k, body, fresh),
        havoc_ok(k, c0, fresh),
        che.len() == k.cv.len(),
        chb.len() == body.len(),
        run(c0, seg_e(k), che) is Ok,
        run(run(c0, seg_e(k), che)->Ok_0, seg_a(k), nos(k.fp.len())) is Ok,
    ensures ({
        let c1 = run(c0, seg_e(k), che)->Ok_0;
        let cs1 = run(c1, seg_a(k), nos(k.fp.len()))->Ok_0;
        run(c1, body, chb) is Ok && endcheck(c1.m, cs1.m, run(c1, body, chb)->Ok_0.m)
    }),
{
    let c1 = run(c0, seg_e(k), che)->Ok_0;
    let na = nos(k.fp.len());
    let cs1 = run(c1, seg_a(k), na)->Ok_0;
    let pb = pbody(body, fresh);
    assert(proof_inst_ok(k, body, fresh, c0, che, chb));
    if run(c1, pb, chb) == SOut::Ub(false) {
        lemma_w_witness(c1, pb, chb);
        lemma_seg_e_prot(k, pv, body);
        lemma_seg_a_plain(k);
        if run(swap_c(c1), pb, swap_chs(pb, chb)) == SOut::Ub(true) {
            let ches = swap_chs(seg_e(k), che);
            let chbs = swap_chs(pb, chb);
            lemma_all_nfu_prot(c0, seg_e(k), che);
            lemma_swap_run(c0, seg_e(k), che);
            lemma_all_nfu_prot(c1, seg_a(k), na);
            lemma_swap_run(c1, seg_a(k), na);
            lemma_run_noretag(swap_c(c1), seg_a(k), swap_chs(seg_a(k), na), na);
            lemma_havoc_swap(k, c0, fresh);
            assert(proof_inst_ok(k, body, fresh, swap_c(c0), ches, chbs));
        } else {
            let chep = proj_chs(seg_e(k), che);
            let chbp = proj_chs(pb, chb);
            lemma_all_nwe_noend(c0, seg_e(k), che);
            lemma_proj_run(c0, seg_e(k), che);
            lemma_all_nwe_noend(c1, seg_a(k), na);
            lemma_proj_run(c1, seg_a(k), na);
            lemma_run_noretag(proj_c(c1), seg_a(k), proj_chs(seg_a(k), na), na);
            lemma_havoc_proj(k, c0, fresh);
            assert(proof_inst_ok(k, body, fresh, proj_c(c0), chep, chbp));
        }
    }
    lemma_pbody(c1, body, fresh, chb);
}

// ---------------------------------------------------------------------------------------------
// The call at the placement the proof covered
// ---------------------------------------------------------------------------------------------

/// The caller's configuration with the argument variables' own references dropped: what the
/// proof's havoc can produce.
pub open spec fn strip(k: Call, env: Map<nat, SPtr>) -> Map<nat, SPtr> {
    Map::new(env.dom(), |v: nat| if is_cv(k, v) { plain(env[v]) } else { env[v] })
}

pub proof fn lemma_strip(k: Call, m: SMon, env: Map<nat, SPtr>)
    requires env_ok(m, env),
    ensures
        eq_up(k, env, strip(k, env)),
        env_ok(m, strip(k, env)),
        forall|v: nat| #[trigger] get(strip(k, env), v) == (if is_cv(k, v) { plain(get(env, v)) } else {
            get(env, v)
        }),
{
    let e2 = strip(k, env);
    assert forall|v: nat| #[trigger] get(e2, v) == (if is_cv(k, v) { plain(get(env, v)) } else {
        get(env, v)
    }) by {}
    assert forall|v: nat| e2.dom().contains(v) implies ptr_ok(m, #[trigger] e2[v]) by {
        assert(ptr_ok(m, env[v]));
    }
}

pub open spec fn args_known(k: Call, c: Cfg) -> bool {
    forall|i: int| 0 <= i < k.cv.len() ==> (#[trigger] k.entry[i] is Out || get(c.env, k.cv[i]) is Tag)
}

/// A slot filled while the other is filled is not above it.
pub proof fn lemma_fill_rel_step(c: Cfg, st: Stmt, ch: Ch)
    requires sstep(c, st, ch) is Ok,
    ensures ({
        let c2 = sstep(c, st, ch)->Ok_0;
        &&& (c.m.t is Some && (c.m.w is None || !c.m.wt)) ==> (c2.m.t is Some && (c2.m.w is None
            || !c2.m.wt))
        &&& (c.m.w is Some && (c.m.t is None || !c.m.tw)) ==> (c2.m.w is Some && (c2.m.t is None
            || !c2.m.tw))
    }),
{
    lemma_step_slots(c, st, ch);
    match st {
        Stmt::Retag { dst, src, g } => {
            if let SPtr::Tag { w, t, own } = get(c.env, src) {
                if g.covers && !new_is_cell(g) {
                    lemma_proj_acc(c.m, w, t, false);
                }
            }
        },
        _ => {},
    }
}

pub proof fn lemma_fill_rel(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires run(c, ss, chs) is Ok,
    ensures ({
        let c2 = run(c, ss, chs)->Ok_0;
        &&& (c.m.t is Some && (c.m.w is None || !c.m.wt)) ==> (c2.m.w is None || !c2.m.wt)
        &&& (c.m.w is Some && (c.m.t is None || !c.m.tw)) ==> (c2.m.t is None || !c2.m.tw)
    }),
    decreases ss.len(),
{
    if ss.len() > 0 {
        lemma_fill_rel_step(c, ss[0], chs[0]);
        lemma_fill_rel(sstep(c, ss[0], chs[0])->Ok_0, ss.drop_first(), chs.drop_first());
    }
}

pub proof fn lemma_sim_run_ok(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, ss: Seq<Stmt>,
    chs: Seq<Ch>, chs2: Seq<Ch>)
    requires
        rel(b, s, dw, dt, pv),
        stmts_ok(ss, pv),
        no_retag(ss),
        run(b, ss, chs) is Ok,
        run(s, ss, chs2) is Ok,
    ensures exists|dw2: bool, dt2: bool| #[trigger] rel(run(b, ss, chs)->Ok_0, run(s, ss, chs2)->Ok_0,
        dw2, dt2, pv) && (dw2 ==> (dw || b.m.w is None)) && (dt2 ==> (dt || b.m.t is None)),
    decreases ss.len(),
{
    if ss.len() == 0 {
        assert(rel(run(b, ss, chs)->Ok_0, run(s, ss, chs2)->Ok_0, dw, dt, pv));
    } else {
        assert(stmt_ok(ss[0], pv));
        assert(!(ss[0] is Retag));
        lemma_sim_step(b, s, dw, dt, pv, ss[0], chs[0]);
        assert(sstep(s, ss[0], adj(b.m, chs[0])) == sstep(s, ss[0], chs2[0]));
        let b2 = sstep(b, ss[0], chs[0])->Ok_0;
        let s2 = sstep(s, ss[0], chs2[0])->Ok_0;
        lemma_step_slots(b, ss[0], chs[0]);
        let dw2 = dwn(b, s, dw, ss[0], chs[0]);
        let dt2 = dtn(b, s, dt, ss[0], chs[0]);
        assert(stmts_ok(ss.drop_first(), pv)) by {
            assert forall|i: int| 0 <= i < ss.drop_first().len() implies stmt_ok(
                #[trigger] ss.drop_first()[i], pv) by {
                assert(ss.drop_first()[i] == ss[i + 1]);
            }
        }
        assert(no_retag(ss.drop_first())) by {
            assert forall|n: int| 0 <= n < ss.drop_first().len() implies !(
                #[trigger] ss.drop_first()[n] is Retag) by {
                assert(ss.drop_first()[n] == ss[n + 1]);
            }
        }
        lemma_sim_run_ok(b2, s2, dw2, dt2, pv, ss.drop_first(), chs.drop_first(), chs2.drop_first());
    }
}

pub proof fn lemma_rel_sub(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, pv2: ISet<nat>)
    requires rel(b, s, dw, dt, pv), pv2.subset_of(pv),
    ensures rel(b, s, dw, dt, pv2),
{
    assert forall|v: nat| var_rel(#[trigger] get(b.env, v), get(s.env, v), dw, dt, pv2.contains(v)) by {
        assert(var_rel(get(b.env, v), get(s.env, v), dw, dt, pv.contains(v)));
    }
}

pub open spec fn is_out(k: Call, v: nat) -> bool {
    exists|j: int| 0 <= j < k.outs.len() && k.outs[j] == v
}

pub open spec fn avs(k: Call) -> ISet<nat> {
    ISet::new(|v: nat| exists|i: int| 0 <= i < k.av.len() && k.av[i] == v)
}

/// The stub's havoc forgets the body's outputs.
pub proof fn lemma_seg_f(k: Call, c: Cfg, chs: Seq<Ch>)
    ensures
        run(c, seg_f(k), chs) is Ok,
        run(c, seg_f(k), chs)->Ok_0.m == c.m,
        forall|v: nat| #[trigger] get(run(c, seg_f(k), chs)->Ok_0.env, v) == (if is_out(k, v) {
            SPtr::Unknown
        } else {
            get(c.env, v)
        }),
    decreases k.outs.len(),
{
    if k.outs.len() > 0 {
        let k2 = Call { outs: k.outs.drop_first(), ..k };
        let c2 = set(c, k.outs[0], SPtr::Unknown);
        assert(seg_f(k)[0] == Stmt::Forget { dst: k.outs[0] });
        assert(seg_f(k).drop_first() =~= seg_f(k2));
        lemma_seg_f(k2, c2, chs.drop_first());
        assert forall|v: nat| #[trigger] get(run(c, seg_f(k), chs)->Ok_0.env, v) == (if is_out(k, v) {
            SPtr::Unknown
        } else {
            get(c.env, v)
        }) by {
            if is_out(k2, v) {
                let j = choose|j: int| 0 <= j < k2.outs.len() && k2.outs[j] == v;
                assert(k.outs[j + 1] == v);
            }
            if is_out(k, v) && v != k.outs[0] {
                let j = choose|j: int| 0 <= j < k.outs.len() && k.outs[j] == v;
                assert(k2.outs[j - 1] == v);
            }
        }
    } else {
        assert forall|v: nat| !is_out(k, v) by {}
    }
}

pub proof fn lemma_seg_p_ok(k: Call, body: Seq<Stmt>, pv: ISet<nat>)
    requires call_wf(k, body, pv),
    ensures stmts_ok(seg_p(k), pv.union(avs(k))), no_retag(seg_p(k)),
{
    let sp = seg_p(k);
    let n1 = k.ends.len();
    assert forall|i: int| 0 <= i < sp.len() implies stmt_ok(#[trigger] sp[i], pv.union(avs(k))) by {
        if i < n1 {
            assert(sp[i] == Stmt::End { v: k.av[k.ends[i] as int] });
            assert(k.ends[i] < k.cv.len());
            assert(avs(k).contains(k.av[k.ends[i] as int]));
        } else {
            assert(sp[i] == Stmt::Forget { dst: k.av[i - n1] });
        }
    }
    assert forall|i: int| 0 <= i < sp.len() implies !(#[trigger] sp[i] is Retag) by {
        if i < n1 {
            assert(sp[i] == Stmt::End { v: k.av[k.ends[i] as int] });
        } else {
            assert(sp[i] == Stmt::Forget { dst: k.av[i - n1] });
        }
    }
}

pub proof fn lemma_segs_cv(k: Call, body: Seq<Stmt>, pv: ISet<nat>)
    requires call_wf(k, body, pv),
    ensures cvs_ok(k, seg_e(k)), cvs_ok(k, body), cvs_ok(k, seg_a(k)), cvs_ok(k, seg_f(k)), cvs_ok(k,
        seg_p(k)),
{
    assert forall|n: int| 0 <= n < seg_e(k).len() implies cv_ok(k, #[trigger] seg_e(k)[n]) by {
        assert(seg_e(k)[n] == entry_stmt(k, n));
    }
    assert forall|n: int| 0 <= n < body.len() implies cv_ok(k, #[trigger] body[n]) by {}
    let sp = seg_p(k);
    let n1 = k.ends.len();
    assert forall|n: int| 0 <= n < sp.len() implies cv_ok(k, #[trigger] sp[n]) by {
        if n < n1 {
            assert(sp[n] == Stmt::End { v: k.av[k.ends[n] as int] });
            assert(k.ends[n] < k.cv.len());
            if is_cv(k, k.av[k.ends[n] as int]) {
                let i = choose|i: int| 0 <= i < k.cv.len() && k.cv[i] == k.av[k.ends[n] as int];
                assert(k.av[k.ends[n] as int] != k.cv[i]);
            }
        } else {
            assert(sp[n] == Stmt::Forget { dst: k.av[n - n1] });
        }
    }
}

/// Before the protector ends: the body's configuration and the stub's are related, with the
/// slots filled inside the body dead.
#[verifier::spinoff_prover]
pub proof fn lemma_pre_p(k: Call, body: Seq<Stmt>, pv: ISet<nat>, c1: Cfg, cs1: Cfg, c2: Cfg,
    sf: Cfg, chb: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        body_unprot(body),
        cinv(c1),
        run(c1, seg_a(k), nos(k.fp.len())) == SOut::Ok(cs1),
        run(c1, body, chb) == SOut::Ok(c2),
        chb.len() == body.len(),
        endcheck(c1.m, cs1.m, c2.m),
        sf.m == cs1.m,
        forall|v: nat| #[trigger] get(sf.env, v) == (if is_out(k, v) { SPtr::Unknown } else { get(
            cs1.env, v) }),
        cinv(sf),
    ensures
        rel(c2, sf, c1.m.w is None && c2.m.w is Some, c1.m.t is None && c2.m.t is Some, pv.union(
            avs(k))),
{
    let dw = c1.m.w is None && c2.m.w is Some;
    let dt = c1.m.t is None && c2.m.t is Some;
    let pvf = pv.union(avs(k));
    lemma_run_inv(c1, body, chb);
    lemma_run_slots(c1, body, chb);
    lemma_seg_a_plain(k);
    lemma_run_slots(c1, seg_a(k), nos(k.fp.len()));
    lemma_run_noretag(c1, seg_a(k), nos(k.fp.len()), nos(k.fp.len()));
    lemma_fill_rel(c1, body, chb);
    assert(body_unprot(body));
    assert(cinv(c1) && run(c1, body, chb) is Ok);
    assert(srel(c2.m.w, sf.m.w, dw));
    assert(srel(c2.m.t, sf.m.t, dt));
    assert forall|v: nat| var_rel(#[trigger] get(c2.env, v), get(sf.env, v), dw, dt, pvf.contains(v)) by {
        if is_out(k, v) {
            let j = choose|j: int| 0 <= j < k.outs.len() && k.outs[j] == v;
            assert(!pv.contains(k.outs[j]));
            if avs(k).contains(v) {
                let i = choose|i: int| 0 <= i < k.av.len() && k.av[i] == v;
                assert(k.av[i] != k.outs[j]);
            }
        } else {
            assert(!writes_in(body, v)) by {
                if writes_in(body, v) {
                    let n = choose|n: int| 0 <= n < body.len() && #[trigger] st_writes(body[n], v);
                    assert(exists|j: int| 0 <= j < k.outs.len() && k.outs[j] == v);
                }
            }
            lemma_run_frame(c1, body, chb, v);
            assert(!writes_in(seg_a(k), v));
            lemma_run_frame(c1, seg_a(k), nos(k.fp.len()), v);
            lemma_get_ok(c1.m, c1.env, v);
        }
    }
    assert(env_rel(c2.env, sf.env, dw, dt, pvf));
}

/// The call, at a byte whose placement the proof covered: if the body's run of the call fails,
/// the stub's run of the call fails (in the same instance); if neither fails, the stub's
/// configuration after the return is related to the body's.
pub proof fn lemma_call_same(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, c: Cfg,
    che: Seq<Ch>, chb: Seq<Ch>, chp: Seq<Ch>, chz: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok(k, body, fresh),
        body_unprot(body),
        cinv(c),
        args_known(k, c),
        fresh ==> (c.m.w is None && c.m.t is None),
        che.len() == k.cv.len(),
        chb.len() == body.len(),
        chp.len() == seg_p(k).len(),
        chz.len() == seg_a(k).len() + seg_f(k).len() + seg_p(k).len(),
    ensures ({
        let bo = run(c, call_body(k, body), che + chb + chp);
        let so = run(c, call_stub(k), che + chz);
        &&& failed(bo) ==> failed(so)
        &&& (bo is Ok && so is Ok) ==> exists|dw: bool, dt: bool| #[trigger] rel(bo->Ok_0, so->Ok_0,
            dw, dt, pv) && (dw ==> c.m.w is None) && (dt ==> c.m.t is None)
    }),
{
    let e = seg_e(k);
    let a = seg_a(k);
    let f = seg_f(k);
    let p = seg_p(k);
    let na = nos(k.fp.len());
    let cha = chz.subrange(0, a.len() as int);
    let chf = chz.subrange(a.len() as int, (a.len() + f.len()) as int);
    let chq = chz.subrange((a.len() + f.len()) as int, chz.len() as int);
    assert(chz =~= cha + chf + chq);
    assert(call_body(k, body) =~= e + (body + p));
    assert(che + chb + chp =~= che + (chb + chp));
    assert(call_stub(k) =~= e + (a + (f + p)));
    assert(che + chz =~= che + (cha + (chf + chq)));
    lemma_run_append(c, e, body + p, che, chb + chp);
    lemma_run_append(c, e, a + (f + p), che, cha + (chf + chq));
    // The proof's instance for this caller.
    lemma_strip(k, c.m, c.env);
    let c0 = mk(c.m, strip(k, c.env));
    assert forall|i: int| 0 <= i < k.cv.len() implies (#[trigger] k.entry[i] is Out || plain_tag(get(
        c0.env, k.cv[i]))) by {
        assert(is_cv(k, k.cv[i]));
    }
    assert(havoc_ok(k, c0, fresh));
    lemma_segs_cv(k, body, pv);
    lemma_up_run(k, c, c0, e, che);
    if let SOut::Ok(c1) = run(c, e, che) {
        let c1_0 = run(c0, e, che)->Ok_0;
        lemma_run_inv(c, e, che);
        lemma_run_append(c1, body, p, chb, chp);
        lemma_run_append(c1, a, f + p, cha, chf + chq);
        lemma_seg_a_plain(k);
        lemma_run_noretag(c1, a, cha, na);
        lemma_run_noretag(c1_0, a, na, na);
        lemma_up_run(k, c1, c1_0, a, na);
        if let SOut::Ok(cs1) = run(c1, a, na) {
            let cs1_0 = run(c1_0, a, na)->Ok_0;
            lemma_obligation_body(k, body, fresh, pv, c0, che, chb);
            lemma_up_run(k, c1, c1_0, body, chb);
            let c2 = run(c1, body, chb)->Ok_0;
            lemma_run_inv(c1, a, na);
            lemma_run_append(cs1, f, p, chf, chq);
            lemma_seg_f(k, cs1, chf);
            let sf = run(cs1, f, chf)->Ok_0;
            lemma_run_inv(cs1, f, chf);
            lemma_pre_p(k, body, pv, c1, cs1, c2, sf, chb);
            let dw = c1.m.w is None && c2.m.w is Some;
            let dt = c1.m.t is None && c2.m.t is Some;
            let pvf = pv.union(avs(k));
            lemma_seg_p_ok(k, body, pv);
            lemma_run_noretag(sf, p, chq, chq);
            if failed(run(c2, p, chp)) {
                lemma_sim_run(c2, sf, dw, dt, pvf, p, chp);
                let chs2 = choose|chs2: Seq<Ch>| chs2.len() == p.len() && failed(#[trigger] run(sf,
                    p, chs2));
                lemma_run_noretag(sf, p, chs2, chq);
            } else if run(sf, p, chq) is Ok {
                lemma_sim_run_ok(c2, sf, dw, dt, pvf, p, chp, chq);
                let (dw2, dt2) = choose|dw2: bool, dt2: bool| #[trigger] rel(run(c2, p, chp)->Ok_0, run(
                    sf, p, chq)->Ok_0, dw2, dt2, pvf) && (dw2 ==> (dw || c2.m.w is None)) && (dt2 ==> (
                    dt || c2.m.t is None));
                lemma_rel_sub(run(c2, p, chp)->Ok_0, run(sf, p, chq)->Ok_0, dw2, dt2, pvf, pv);
                lemma_run_slots(c, e, che);
                lemma_run_slots(c1, body, chb);
                assert(dw2 ==> c.m.w is None);
                assert(dt2 ==> c.m.t is None);
            }
        }
    }
}

// =============================================================================================
// Part 6. The theorem, at a placement the proof covered
// =============================================================================================

pub open spec fn init_cfg() -> Cfg {
    Cfg { m: SMon { w: None, t: None, tw: false, wt: false }, env: Map::empty() }
}

/// A run fails in a way Kani reports: `W` rejects an event, or the checks cannot decide one.
pub open spec fn kani_fails(o: SOut) -> bool {
    o == SOut::Ub(true) || o is Unsup
}

/// From the call on: if the program with the body fails in some instance, the program with the
/// stub fails in some instance (both slots checked).
pub proof fn theorem_call_cont(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, c: Cfg,
    cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok(k, body, fresh),
        body_unprot(body),
        stmts_ok(cont, pv),
        cinv(c),
        args_known(k, c),
        fresh ==> (c.m.w is None && c.m.t is None),
        chs.len() == call_body(k, body).len() + cont.len(),
        failed(run(c, call_body(k, body) + cont, chs)),
    ensures exists|chs2: Seq<Ch>| chs2.len() == call_stub(k).len() + cont.len() && failed(
        #[trigger] run(c, call_stub(k) + cont, chs2)),
{
    let nb = call_body(k, body).len();
    let n_e = k.cv.len();
    let che = chs.subrange(0, n_e as int);
    let chb = chs.subrange(n_e as int, (n_e + body.len()) as int);
    let chp = chs.subrange((n_e + body.len()) as int, nb as int);
    let chc = chs.subrange(nb as int, chs.len() as int);
    let chz = nos(seg_a(k).len() + seg_f(k).len() + seg_p(k).len());
    assert(chs =~= (che + chb + chp) + chc);
    assert(call_body(k, body).len() == n_e + body.len() + seg_p(k).len());
    lemma_run_append(c, call_body(k, body), cont, che + chb + chp, chc);
    lemma_call_same(k, body, fresh, pv, c, che, chb, chp, chz);
    assert(call_stub(k).len() == (che + chz).len());
    let bo = run(c, call_body(k, body), che + chb + chp);
    let so = run(c, call_stub(k), che + chz);
    if failed(bo) {
        lemma_run_append(c, call_stub(k), cont, che + chz, chc);
        assert(failed(run(c, call_stub(k) + cont, (che + chz) + chc)));
    } else if failed(so) {
        lemma_run_append(c, call_stub(k), cont, che + chz, chc);
        assert(failed(run(c, call_stub(k) + cont, (che + chz) + chc)));
    } else {
        let (dw, dt) = choose|dw: bool, dt: bool| rel(bo->Ok_0, so->Ok_0, dw, dt, pv);
        lemma_sim_run(bo->Ok_0, so->Ok_0, dw, dt, pv, cont, chc);
        let chs2 = choose|chs2: Seq<Ch>| chs2.len() == cont.len() && failed(#[trigger] run(
            so->Ok_0, cont, chs2));
        lemma_run_append(c, call_stub(k), cont, che + chz, chs2);
        assert(failed(run(c, call_stub(k) + cont, (che + chz) + chs2)));
    }
}

pub proof fn lemma_init_fixed()
    ensures swap_c(init_cfg()) == init_cfg(), proj_c(init_cfg()) == init_cfg(), cinv(init_cfg()),
{
    assert(init_cfg().env.map_values(|p: SPtr| swap_p(p)) =~= init_cfg().env);
    assert(init_cfg().env.map_values(|p: SPtr| proj_p(p)) =~= init_cfg().env);
}

/// Some instance fails (both slots checked) exactly when some instance fails as Kani reports
/// it: a run that fails on `T` alone has a run, from the same start, that fails on `W`.
pub proof fn lemma_kani_witness(ss: Seq<Stmt>, chs: Seq<Ch>)
    requires failed(run(init_cfg(), ss, chs)), chs.len() == ss.len(),
    ensures exists|chs2: Seq<Ch>| chs2.len() == ss.len() && kani_fails(#[trigger] run(init_cfg(), ss, chs2)),
{
    lemma_init_fixed();
    if run(init_cfg(), ss, chs) == SOut::Ub(false) {
        lemma_w_witness(init_cfg(), ss, chs);
        if run(init_cfg(), ss, swap_chs(ss, chs)) == SOut::Ub(true) {
            assert(kani_fails(run(init_cfg(), ss, swap_chs(ss, chs))));
        } else {
            assert(kani_fails(run(init_cfg(), ss, proj_chs(ss, chs))));
        }
    } else {
        assert(kani_fails(run(init_cfg(), ss, chs)));
    }
}

/// **Stub soundness, at a placement the proof covered.** A program: a prefix of the
/// caller, a call of `f`, the rest of the caller. If `f`'s footprint proof passed at this byte
/// (`proof_ok`, for this placement of the arguments), then whenever some instance of the
/// program with `f`'s body fails (any slot, so in particular whenever Kani reports a failure for
/// it), some instance of the program with the stub fails as Kani reports it (`W` rejects an
/// event, or one is undecided).
pub proof fn theorem_stub_sound_same(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>,
    pre: Seq<Stmt>, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok(k, body, fresh),
        body_unprot(body),
        stmts_ok(cont, pv),
        chs.len() == pre.len() + call_body(k, body).len() + cont.len(),
        failed(run(init_cfg(), pre + (call_body(k, body) + cont), chs)),
        // At the call: every argument at this byte has a tag the checks know, and at memory the
        // body allocates no slot is filled yet.
        run(init_cfg(), pre, chs.subrange(0, pre.len() as int)) is Ok ==> ({
            let c = run(init_cfg(), pre, chs.subrange(0, pre.len() as int))->Ok_0;
            args_known(k, c) && (fresh ==> (c.m.w is None && c.m.t is None))
        }),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == pre.len() + call_stub(k).len() + cont.len() && kani_fails(
            #[trigger] run(init_cfg(), pre + (call_stub(k) + cont), chs2)),
{
    let chp = chs.subrange(0, pre.len() as int);
    let chr = chs.subrange(pre.len() as int, chs.len() as int);
    assert(chs =~= chp + chr);
    lemma_init_fixed();
    lemma_run_append(init_cfg(), pre, call_body(k, body) + cont, chp, chr);
    let ps = pre + (call_stub(k) + cont);
    if let SOut::Ok(c) = run(init_cfg(), pre, chp) {
        lemma_run_inv(init_cfg(), pre, chp);
        theorem_call_cont(k, body, fresh, pv, c, cont, chr);
        let chs3 = choose|chs2: Seq<Ch>| chs2.len() == call_stub(k).len() + cont.len() && failed(
            #[trigger] run(c, call_stub(k) + cont, chs2));
        lemma_run_append(init_cfg(), pre, call_stub(k) + cont, chp, chs3);
        lemma_kani_witness(ps, chp + chs3);
    } else {
        let chs3 = nos((call_stub(k) + cont).len());
        lemma_run_append(init_cfg(), pre, call_stub(k) + cont, chp, chs3);
        lemma_kani_witness(ps, chp + chs3);
    }
}

/// A run reads the choices of its statements only.
pub proof fn lemma_run_choices(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>, chs2: Seq<Ch>)
    requires chs2.len() == ss.len(), chs.len() >= ss.len(),
        forall|i: int| 0 <= i < ss.len() ==> chs[i] == chs2[i],
    ensures run(c, ss, chs) == run(c, ss, chs2),
    decreases ss.len(),
{
    if ss.len() > 0 {
        assert(chs[0] == chs2[0]);
        if let SOut::Ok(c2) = sstep(c, ss[0], chs[0]) {
            assert forall|i: int| 0 <= i < ss.drop_first().len() implies chs.drop_first()[i]
                == chs2.drop_first()[i] by {
                assert(chs[i + 1] == chs2[i + 1]);
            }
            lemma_run_choices(c2, ss.drop_first(), chs.drop_first(), chs2.drop_first());
        }
    }
}

// =============================================================================================
// Part 7. Placement: a protected source and another source at a written byte (the sources check's
// protected sources)
// =============================================================================================
//
// The sources check counts unprotected sources only. The reason: where a protected source (a
// reference or `Box` argument, whose entry retag is protected) has a footprint item at the byte,
// another source has one too, and some item writes, the stub's own run is undefined behavior in the
// instance that watches the protected source's entry retag (`lemma_protected_mix`), in every
// order.
// Likewise where a protected argument's entry retag covers the byte and another source's item
// writes it.

/// A sequence of accesses on one node: (local, write).
pub open spec fn nrun(n: WNode, evs: Seq<(bool, bool)>) -> Option<WNode>
    decreases evs.len(),
{
    if evs.len() == 0 {
        Some(n)
    } else {
        match kstep(n, bk(evs[0].0), evs[0].1) {
            Some(n2) => nrun(n2, evs.drop_first()),
            None => None,
        }
    }
}

/// What a successful sequence of accesses on a protected node has seen.
pub open spec fn protected_seen_inv(n: WNode, l: bool, lw: bool, fr: bool, fw: bool) -> bool {
    &&& l ==> (n.initialized && n.perm != Perm::Disabled)
    &&& lw ==> n.perm == Perm::Active
    &&& fr ==> (n.perm == Perm::Frozen || n.perm == Perm::Disabled || (n.perm matches Perm::Reserved {
        conflicted: true,
        ..
    }))
    &&& fw ==> (n.perm == Perm::Disabled && !l)
}

pub proof fn lemma_psrc_step(n: WNode, l: bool, lw: bool, fr: bool, fw: bool, local: bool, wr: bool)
    requires sn_ok(n), n.protected, protected_seen_inv(n, l, lw, fr, fw), kstep(n, bk(local), wr) is Some,
    ensures ({
        let n2 = kstep(n, bk(local), wr)->Some_0;
        &&& sn_ok(n2) && n2.protected
        &&& protected_seen_inv(n2, l || local, lw || (local && wr), fr || (!local && !wr), fw || (!local && wr))
    }),
{
    if local {
        lemma_sn_local(n, wr);
    } else {
        lemma_sn_foreign(n, wr);
    }
}

pub open spec fn has_ev(evs: Seq<(bool, bool)>, local: bool, wr: bool) -> bool {
    exists|i: int| 0 <= i < evs.len() && #[trigger] evs[i] == (local, wr)
}

pub proof fn lemma_psrc_run(n: WNode, evs: Seq<(bool, bool)>, l: bool, lw: bool, fr: bool, fw: bool)
    requires sn_ok(n), n.protected, protected_seen_inv(n, l, lw, fr, fw), nrun(n, evs) is Some,
    ensures ({
        let l2 = l || has_ev(evs, true, false) || has_ev(evs, true, true);
        let lw2 = lw || has_ev(evs, true, true);
        let fr2 = fr || has_ev(evs, false, false);
        let fw2 = fw || has_ev(evs, false, true);
        protected_seen_inv(nrun(n, evs)->Some_0, l2, lw2, fr2, fw2)
    }),
    decreases evs.len(),
{
    if evs.len() > 0 {
        let (local, wr) = evs[0];
        lemma_psrc_step(n, l, lw, fr, fw, local, wr);
        let n2 = kstep(n, bk(local), wr)->Some_0;
        let rest = evs.drop_first();
        lemma_psrc_run(n2, rest, l || local, lw || (local && wr), fr || (!local && !wr), fw || (!local
            && wr));
        assert forall|x: bool, y: bool| has_ev(evs, x, y) == ((evs[0] == (x, y)) || has_ev(rest, x,
            y)) by {
            if has_ev(evs, x, y) {
                let i = choose|i: int| 0 <= i < evs.len() && #[trigger] evs[i] == (x, y);
                if i > 0 {
                    assert(rest[i - 1] == (x, y));
                }
            }
            if has_ev(rest, x, y) {
                let i = choose|i: int| 0 <= i < rest.len() && #[trigger] rest[i] == (x, y);
                assert(evs[i + 1] == (x, y));
            }
            if evs[0] == (x, y) {
                assert(evs[0] == (x, y));
            }
        }
    }
}

/// On a protected node, accesses that include a local one, a foreign one
/// and a write cannot all be allowed.
pub proof fn lemma_protected_mix(n: WNode, evs: Seq<(bool, bool)>)
    requires
        sn_ok(n),
        n.protected,
        has_ev(evs, true, false) || has_ev(evs, true, true),
        has_ev(evs, false, false) || has_ev(evs, false, true),
        has_ev(evs, true, true) || has_ev(evs, false, true),
    ensures nrun(n, evs) is None,
{
    if nrun(n, evs) is Some {
        lemma_psrc_run(n, evs, false, false, false, false);
    }
}

/// On a protected node that is initialized and not Disabled, a foreign write among the
/// accesses cannot be allowed.
pub proof fn lemma_protected_mix_init(n: WNode, evs: Seq<(bool, bool)>)
    requires sn_ok(n), n.protected, n.initialized, n.perm != Perm::Disabled, has_ev(evs, false, true),
    ensures nrun(n, evs) is None,
{
    if nrun(n, evs) is Some {
        lemma_psrc_run(n, evs, true, n.perm == Perm::Active, false, false);
    }
}

pub open spec fn empty_m(m: SMon) -> bool {
    m.w is None && m.t is None
}

/// With no slot filled and no choice, a run fills nothing and rejects nothing.
pub proof fn lemma_empty_run(c: Cfg, ss: Seq<Stmt>)
    requires empty_m(c.m),
    ensures
        run(c, ss, nos(ss.len())) is Ok ==> empty_m(run(c, ss, nos(ss.len()))->Ok_0.m),
        !(run(c, ss, nos(ss.len())) is Ub),
    decreases ss.len(),
{
    if ss.len() > 0 {
        let st = ss[0];
        assert(nos(ss.len())[0] == Ch::No);
        assert(nos(ss.len()).drop_first() =~= nos((ss.len() - 1) as nat));
        match st {
            Stmt::Retag { dst, src, g } => {
                if let SPtr::Tag { w, t, own } = get(c.env, src) {
                    if g.covers && !new_is_cell(g) {
                        lemma_proj_acc(c.m, w, t, false);
                    }
                }
            },
            Stmt::Dealloc { v } => {
                if let SPtr::Tag { w, t, own } = get(c.env, v) {
                    lemma_proj_acc(c.m, w, t, true);
                }
            },
            Stmt::Acc { v, wr } => {
                if let SPtr::Tag { w, t, own } = get(c.env, v) {
                    lemma_proj_acc(c.m, w, t, wr);
                }
            },
            _ => {},
        }
        if let SOut::Ok(c2) = sstep(c, st, Ch::No) {
            lemma_empty_run(c2, ss.drop_first());
        }
    }
}

/// The events of the footprint's items on `W` when `W` holds argument `p`'s entry retag:
/// local for `p`'s items, foreign for the others'.
pub open spec fn fp_evs(k: Call, p: nat) -> Seq<(bool, bool)> {
    Seq::new(k.fp.len(), |j: int| (k.fp[j].0 == p, k.fp[j].1))
}

/// `W` holds `p`'s entry retag, `T` is free, and only `p`'s tag local is below `W`.
pub open spec fn wit_cfg(k: Call, c: Cfg, p: nat) -> bool {
    &&& c.m.w is Some && c.m.t is None
    &&& sn_ok(c.m.w->Some_0) && c.m.w->Some_0.protected
    &&& get(c.env, k.av[p as int]) is Tag ==> get(c.env, k.av[p as int])->Tag_w
    &&& forall|v: nat| v != k.av[p as int] ==> !(#[trigger] get(c.env, v) matches SPtr::Tag { w: true, .. })
}

/// The footprint's accesses from a witness configuration: if they are all allowed, so are
/// their events on `W`'s node.
pub proof fn lemma_a_witness(k: Call, c: Cfg, p: nat, chs: Seq<Ch>)
    requires
        wit_cfg(k, c, p),
        p < k.av.len(),
        forall|j: int| 0 <= j < k.fp.len() ==> (#[trigger] k.fp[j]).0 < k.av.len(),
        forall|j: int| 0 <= j < k.fp.len() ==> ((#[trigger] k.fp[j]).2 ==> k.fp[j].1),
        forall|i: int, j: int| 0 <= i < j < k.av.len() ==> k.av[i] != k.av[j],
        run(c, seg_a(k), chs) is Ok,
    ensures nrun(c.m.w->Some_0, fp_evs(k, p)) is Some,
    decreases k.fp.len(),
{
    if k.fp.len() > 0 {
        let k2 = Call { fp: k.fp.drop_first(), ..k };
        let (i, wr, d) = k.fp[0];
        if d {
            assert(seg_a(k)[0] == Stmt::Dealloc { v: k.av[i as int] });
            assert(wr);
        } else {
            assert(seg_a(k)[0] == Stmt::Acc { v: k.av[i as int], wr });
        }
        assert(seg_a(k).drop_first() =~= seg_a(k2));
        assert(fp_evs(k, p).drop_first() =~= fp_evs(k2, p));
        assert(fp_evs(k, p)[0] == (i == p, wr));
        let v = k.av[i as int];
        if i != p {
            assert(v != k.av[p as int]);
        }
        let n = c.m.w->Some_0;
        if let SPtr::Tag { w, t, own } = get(c.env, v) {
            assert(w == (i == p));
            let c2 = sstep(c, seg_a(k)[0], chs[0])->Ok_0;
            if bk(w) is L {
                lemma_sn_local(n, wr);
            } else {
                lemma_sn_foreign(n, wr);
            }
            assert(wit_cfg(k2, c2, p));
            lemma_a_witness(k2, c2, p, chs.drop_first());
        }
    }
}

pub proof fn lemma_run_one(c: Cfg, st: Stmt, ch: Ch)
    ensures run(c, seq![st], seq![ch]) == sstep(c, st, ch),
{
    assert(seq![st][0] == st);
    assert(seq![ch][0] == ch);
    assert(seq![st].drop_first() =~= Seq::<Stmt>::empty());
    if let SOut::Ok(c2) = sstep(c, st, ch) {
        assert(run(c2, seq![st].drop_first(), seq![ch].drop_first()) == SOut::Ok(c2));
    }
}

/// The footprint's accesses through an unknown pointer are undecided.
pub proof fn lemma_a_known(k: Call, c: Cfg, chs: Seq<Ch>)
    requires run(c, seg_a(k), chs) is Ok,
    ensures forall|j: int| 0 <= j < k.fp.len() ==> get(c.env, k.av[(#[trigger] k.fp[j]).0 as int]) is Tag,
    decreases k.fp.len(),
{
    if k.fp.len() > 0 {
        let k2 = Call { fp: k.fp.drop_first(), ..k };
        if k.fp[0].2 {
            assert(seg_a(k)[0] == Stmt::Dealloc { v: k.av[k.fp[0].0 as int] });
        } else {
            assert(seg_a(k)[0] == Stmt::Acc { v: k.av[k.fp[0].0 as int], wr: k.fp[0].1 });
        }
        assert(seg_a(k).drop_first() =~= seg_a(k2));
        let c2 = sstep(c, seg_a(k)[0], chs[0])->Ok_0;
        lemma_a_known(k2, c2, chs.drop_first());
        assert forall|j: int| 0 <= j < k.fp.len() implies get(c.env, k.av[(#[trigger] k.fp[j]).0 as int]) is Tag by {
            if j > 0 {
                assert(k.fp[j] == k2.fp[j - 1]);
            }
        }
    }
}

/// The entry statements after `p`'s: none of them reads or writes `p`'s tag local.
pub open spec fn after_ok(ss: Seq<Stmt>, avp: nat) -> bool {
    forall|n: int| 0 <= n < ss.len() ==> match #[trigger] ss[n] {
        Stmt::Pass { dst, src } => dst != avp && src != avp,
        Stmt::Forget { dst } => dst != avp,
        Stmt::Retag { dst, src, .. } => dst != avp && src != avp,
        _ => false,
    }
}

pub open spec fn wit_node(n: WNode, init: bool) -> bool {
    sn_ok(n) && n.protected && n.perm != Perm::Active && (init ==> (n.initialized && n.perm
        != Perm::Disabled))
}

pub proof fn lemma_e_after(k: Call, c: Cfg, p: nat, ss: Seq<Stmt>, init: bool)
    requires
        wit_cfg(k, c, p),
        wit_node(c.m.w->Some_0, init),
        after_ok(ss, k.av[p as int]),
    ensures
        run(c, ss, nos(ss.len())) is Ok ==> ({
            let c2 = run(c, ss, nos(ss.len()))->Ok_0;
            wit_cfg(k, c2, p) && wit_node(c2.m.w->Some_0, init) && get(c2.env, k.av[p as int]) == get(
                c.env, k.av[p as int])
        }),
        !(run(c, ss, nos(ss.len())) is Ub),
    decreases ss.len(),
{
    if ss.len() > 0 {
        let st = ss[0];
        assert(nos(ss.len())[0] == Ch::No);
        assert(nos(ss.len()).drop_first() =~= nos((ss.len() - 1) as nat));
        assert(after_ok(ss.drop_first(), k.av[p as int])) by {
            assert forall|n: int| 0 <= n < ss.drop_first().len() implies match #[trigger] ss.drop_first()[n] {
                Stmt::Pass { dst, src } => dst != k.av[p as int] && src != k.av[p as int],
                Stmt::Forget { dst } => dst != k.av[p as int],
                Stmt::Retag { dst, src, .. } => dst != k.av[p as int] && src != k.av[p as int],
                _ => false,
            } by {
                assert(ss.drop_first()[n] == ss[n + 1]);
            }
        }
        assert(match st {
            Stmt::Pass { dst, src } => dst != k.av[p as int] && src != k.av[p as int],
            Stmt::Forget { dst } => dst != k.av[p as int],
            Stmt::Retag { dst, src, .. } => dst != k.av[p as int] && src != k.av[p as int],
            _ => false,
        });
        let n = c.m.w->Some_0;
        match st {
            Stmt::Retag { dst, src, g } => {
                if let SPtr::Tag { w, t, own } = get(c.env, src) {
                    assert(!w);
                    if g.covers && !new_is_cell(g) {
                        lemma_sn_foreign(n, false);
                    }
                }
            },
            _ => {},
        }
        if let SOut::Ok(c2) = sstep(c, st, Ch::No) {
            let avp = k.av[p as int];
            match st {
                Stmt::Retag { dst, src, g } => {
                    if let SPtr::Tag { w, t, own } = get(c.env, src) {
                        let reads = g.covers && !new_is_cell(g);
                        let m1 = if reads { sacc(c.m, w, t, false)->Ok_0 } else { c.m };
                        assert(m1.w is Some && m1.t is None);
                        assert(c2.m == m1);
                        assert(c2.env == c.env.insert(dst, SPtr::Tag { w, t, own: Own::No }));
                    } else {
                        assert(c2.env == c.env.insert(dst, SPtr::Unknown));
                    }
                },
                Stmt::Pass { dst, src } => {
                    assert(src != avp);
                    assert(c2.env == c.env.insert(dst, plain(get(c.env, src))));
                },
                _ => {},
            }
            assert forall|v: nat| v != avp implies !(#[trigger] get(c2.env, v) matches SPtr::Tag {
                w: true,
                ..
            }) by {
                assert(!(get(c.env, v) matches SPtr::Tag { w: true, .. }));
            }
            assert(wit_cfg(k, c2, p));
            lemma_e_after(k, c2, p, ss.drop_first(), init);
        }
    }
}

/// Where the protected source `p` meets another source at a written byte, or `p`'s entry
/// retag covers the byte and another source writes it.
pub open spec fn protected_meet_case(k: Call, p: nat) -> bool {
    &&& p < k.cv.len()
    &&& k.entry[p as int] matches Entry::Ref(g) && !new_is_cell(g) && ({
        let evs = fp_evs(k, p);
        ||| ((has_ev(evs, true, false) || has_ev(evs, true, true)) && (has_ev(evs, false, false)
            || has_ev(evs, false, true)) && (has_ev(evs, true, true) || has_ev(evs, false, true)))
        ||| (g.covers && has_ev(evs, false, true))
    })
}

/// The witness's choices at the entry: `W` at `p`'s retag.
pub open spec fn wit_che(n: nat, p: nat) -> Seq<Ch> {
    Seq::new(n, |i: int| if i == p { Ch::W } else { Ch::No })
}

/// From a configuration with no slot filled, the call with the stub fails in the instance that
/// watches `p`'s entry retag.
pub proof fn lemma_psrc_call(k: Call, body: Seq<Stmt>, pv: ISet<nat>, c: Cfg, p: nat)
    requires call_wf(k, body, pv), protected_meet_case(k, p), empty_m(c.m), cinv(c),
    ensures failed(run(c, seg_e(k) + seg_a(k), wit_che(k.cv.len(), p) + nos(k.fp.len()))),
{
    let n = k.cv.len();
    let e = seg_e(k);
    let e1 = e.subrange(0, p as int);
    let e3 = e.subrange(p as int + 1, n as int);
    let che = wit_che(n, p);
    assert(e =~= e1 + (seq![e[p as int]] + e3));
    assert(che =~= nos(p) + (seq![Ch::W] + nos((n - p - 1) as nat)));
    assert(e1.len() == p);
    lemma_run_append(c, e, seg_a(k), che, nos(k.fp.len()));
    lemma_run_append(c, e1, seq![e[p as int]] + e3, nos(p), seq![Ch::W] + nos((n - p - 1) as nat));
    lemma_empty_run(c, e1);
    if let SOut::Ok(c1) = run(c, e1, nos(p)) {
        lemma_run_inv(c, e1, nos(p));
        lemma_run_append(c1, seq![e[p as int]], e3, seq![Ch::W], nos((n - p - 1) as nat));
        let g = k.entry[p as int]->Ref_0;
        assert(e[p as int] == Stmt::Retag { dst: k.av[p as int], src: k.cv[p as int], g });
        assert(seq![e[p as int]].drop_first() =~= Seq::<Stmt>::empty());
        assert(seq![Ch::W].drop_first() =~= Seq::<Ch>::empty());
        lemma_run_one(c1, e[p as int], Ch::W);
        lemma_get_ok(c1.m, c1.env, k.cv[p as int]);
        assert(after_ok(e3, k.av[p as int])) by {
            assert forall|m: int| 0 <= m < e3.len() implies match #[trigger] e3[m] {
                Stmt::Pass { dst, src } => dst != k.av[p as int] && src != k.av[p as int],
                Stmt::Forget { dst } => dst != k.av[p as int],
                Stmt::Retag { dst, src, .. } => dst != k.av[p as int] && src != k.av[p as int],
                _ => false,
            } by {
                assert(e3[m] == entry_stmt(k, m + p + 1));
                assert(k.av[m + p + 1] != k.av[p as int]);
                assert(k.av[p as int] != k.cv[m + p + 1]);
            }
        }
        if let SOut::Ok(c2) = sstep(c1, e[p as int], Ch::W) {
            if let SPtr::Tag { w, t, own } = get(c1.env, k.cv[p as int]) {
                lemma_sn_new(g);
                assert forall|v: nat| v != k.av[p as int] implies !(#[trigger] get(c2.env, v) matches SPtr::Tag {
                    w: true,
                    ..
                }) by {
                    lemma_get_ok(c1.m, c1.env, v);
                }
                assert(wit_cfg(k, c2, p));
                let init = g.covers;
                assert(wit_node(c2.m.w->Some_0, init));
                lemma_e_after(k, c2, p, e3, init);
                if let SOut::Ok(c3) = run(c2, e3, nos((n - p - 1) as nat)) {
                    if run(c3, seg_a(k), nos(k.fp.len())) is Ok {
                        lemma_a_witness(k, c3, p, nos(k.fp.len()));
                        let evs = fp_evs(k, p);
                        if (has_ev(evs, true, false) || has_ev(evs, true, true)) && (has_ev(evs, false,
                            false) || has_ev(evs, false, true)) && (has_ev(evs, true, true) || has_ev(evs,
                            false, true)) {
                            lemma_protected_mix(c3.m.w->Some_0, evs);
                        } else {
                            lemma_protected_mix_init(c3.m.w->Some_0, evs);
                        }
                    }
                }
            } else {
                // `p`'s pointer is unknown: its retag reads, or its item is undecided.
                if run(c1, seq![e[p as int]] + e3, seq![Ch::W] + nos((n - p - 1) as nat)) is Ok {
                    lemma_run_frame(c2, e3, nos((n - p - 1) as nat), k.av[p as int]);
                    let c3 = run(c2, e3, nos((n - p - 1) as nat))->Ok_0;
                    if run(c3, seg_a(k), nos(k.fp.len())) is Ok {
                        lemma_a_known(k, c3, nos(k.fp.len()));
                        let evs = fp_evs(k, p);
                        let j = choose|j: int| 0 <= j < evs.len() && (#[trigger] evs[j] == (true, false)
                            || evs[j] == (true, true));
                        assert(k.fp[j].0 == p);
                    }
                }
            }
        }
    }
}

/// **The sources check's protected sources.** Where a protected argument `p` has a footprint item
/// at the byte, another argument has one too and an item writes it, or `p`'s entry retag covers the
/// byte and another argument's item writes it, the program with the stub fails as Kani reports
/// it, whatever the caller does: with the instance that watches `p`'s entry retag. No placement
/// of the proof is needed there.
pub proof fn theorem_protected_sources(k: Call, body: Seq<Stmt>, pv: ISet<nat>, p: nat, pre: Seq<Stmt>,
    cont: Seq<Stmt>)
    requires call_wf(k, body, pv), protected_meet_case(k, p),
    ensures exists|chs: Seq<Ch>| kani_fails(#[trigger] run(init_cfg(), pre + (call_stub(k) + cont), chs)),
{
    let n = k.cv.len();
    let rest = seg_f(k) + seg_p(k) + cont;
    let chw = wit_che(n, p) + nos(k.fp.len());
    let chr = nos(rest.len());
    let chs = nos(pre.len()) + (chw + chr);
    let ss = pre + (call_stub(k) + cont);
    assert(call_stub(k) + cont =~= (seg_e(k) + seg_a(k)) + rest);
    lemma_init_fixed();
    lemma_run_append(init_cfg(), pre, call_stub(k) + cont, nos(pre.len()), chw + chr);
    lemma_empty_run(init_cfg(), pre);
    if let SOut::Ok(c) = run(init_cfg(), pre, nos(pre.len())) {
        lemma_run_inv(init_cfg(), pre, nos(pre.len()));
        lemma_psrc_call(k, body, pv, c, p);
        assert((wit_che(n, p) + nos(k.fp.len())).len() == (seg_e(k) + seg_a(k)).len());
        lemma_run_append(c, seg_e(k) + seg_a(k), rest, chw, chr);
    }
    assert(failed(run(init_cfg(), ss, chs)));
    assert(chs.len() == ss.len());
    lemma_kani_witness(ss, chs);
}

// =============================================================================================
// Part 8. Protectors created by the body end before it returns, from the body's shape
// =============================================================================================

/// Every protected retag of the body is followed by the end of its protector through the same
/// variable, which nothing writes in between (a nested call: its entry retags, its body, its
/// protector ends).
pub open spec fn prot_closed(body: Seq<Stmt>) -> bool {
    forall|i: int| 0 <= i < body.len() && (#[trigger] body[i] matches Stmt::Retag { g, .. }) && body[
        i]->Retag_g.is_protected ==> exists|j: int| #[trigger] ends_at(body, i, j)
}

/// The statement at `j` ends the protector of the retag at `i`, and nothing between writes its
/// variable.
pub open spec fn ends_at(body: Seq<Stmt>, i: int, j: int) -> bool {
    &&& i < j < body.len()
    &&& body[j] == (Stmt::End { v: body[i]->Retag_dst })
    &&& forall|n: int| i < n < j ==> !st_writes(#[trigger] body[n], body[i]->Retag_dst)
}

pub open spec fn w_unprot_or_free(c: Cfg) -> bool {
    c.m.w is None || !c.m.w->Some_0.protected
}

/// Once `W` is filled and unprotected, it stays so.
pub proof fn lemma_w_stays_unprot(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires c.m.w is Some, !c.m.w->Some_0.protected, run(c, ss, chs) is Ok,
    ensures run(c, ss, chs)->Ok_0.m.w is Some, !run(c, ss, chs)->Ok_0.m.w->Some_0.protected,
    decreases ss.len(),
{
    if ss.len() > 0 {
        lemma_w_unprot_step(c, ss[0], chs[0]);
        lemma_w_filled_step(c, ss[0], chs[0]);
        lemma_w_stays_unprot(sstep(c, ss[0], chs[0])->Ok_0, ss.drop_first(), chs.drop_first());
    }
}

/// `T` likewise.
pub proof fn lemma_t_stays_unprot(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires c.m.t is Some, !c.m.t->Some_0.protected, run(c, ss, chs) is Ok,
    ensures run(c, ss, chs)->Ok_0.m.t is Some, !run(c, ss, chs)->Ok_0.m.t->Some_0.protected,
    decreases ss.len(),
{
    if ss.len() > 0 {
        let st = ss[0];
        let ch = chs[0];
        lemma_step_slots(c, st, ch);
        match st {
            Stmt::Retag { dst, src, g } => {
                if let SPtr::Tag { w, t, own } = get(c.env, src) {
                    if g.covers && !new_is_cell(g) {
                        lemma_proj_acc(c.m, w, t, false);
                    }
                }
            },
            _ => {},
        }
        lemma_t_stays_unprot(sstep(c, st, ch)->Ok_0, ss.drop_first(), chs.drop_first());
    }
}

/// Between the fill and the end: the variable keeps the own reference and the slot stays filled.
pub proof fn lemma_keep_own_w(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>, v: nat)
    requires
        c.m.w is Some,
        get(c.env, v) == (SPtr::Tag { w: true, t: c.m.tw, own: Own::W }),
        forall|n: int| 0 <= n < ss.len() ==> !st_writes(#[trigger] ss[n], v),
        run(c, ss, chs) is Ok,
    ensures
        run(c, ss, chs)->Ok_0.m.w is Some,
        is_own_w(get(run(c, ss, chs)->Ok_0.env, v)),
    decreases ss.len(),
{
    if ss.len() > 0 {
        lemma_w_filled_step(c, ss[0], chs[0]);
        lemma_step_frame(c, ss[0], chs[0], v);
        lemma_step_slots(c, ss[0], chs[0]);
        let c2 = sstep(c, ss[0], chs[0])->Ok_0;
        assert forall|n: int| 0 <= n < ss.drop_first().len() implies !st_writes(
            #[trigger] ss.drop_first()[n], v) by {
            assert(ss.drop_first()[n] == ss[n + 1]);
        }
        if ss.len() > 1 {
            lemma_keep_own_w_gen(c2, ss.drop_first(), chs.drop_first(), v);
        }
    }
}

/// The same with any own reference of `W` in `v`.
pub proof fn lemma_keep_own_w_gen(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>, v: nat)
    requires
        c.m.w is Some,
        is_own_w(get(c.env, v)),
        forall|n: int| 0 <= n < ss.len() ==> !st_writes(#[trigger] ss[n], v),
        run(c, ss, chs) is Ok,
    ensures
        run(c, ss, chs)->Ok_0.m.w is Some,
        is_own_w(get(run(c, ss, chs)->Ok_0.env, v)),
    decreases ss.len(),
{
    if ss.len() > 0 {
        lemma_w_filled_step(c, ss[0], chs[0]);
        lemma_step_frame(c, ss[0], chs[0], v);
        let c2 = sstep(c, ss[0], chs[0])->Ok_0;
        assert forall|n: int| 0 <= n < ss.drop_first().len() implies !st_writes(
            #[trigger] ss.drop_first()[n], v) by {
            assert(ss.drop_first()[n] == ss[n + 1]);
        }
        lemma_keep_own_w_gen(c2, ss.drop_first(), chs.drop_first(), v);
    }
}

pub proof fn lemma_keep_own_t_gen(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>, v: nat)
    requires
        c.m.t is Some,
        is_own_t(get(c.env, v)),
        forall|n: int| 0 <= n < ss.len() ==> !st_writes(#[trigger] ss[n], v),
        run(c, ss, chs) is Ok,
    ensures
        run(c, ss, chs)->Ok_0.m.t is Some,
        is_own_t(get(run(c, ss, chs)->Ok_0.env, v)),
    decreases ss.len(),
{
    if ss.len() > 0 {
        lemma_step_slots(c, ss[0], chs[0]);
        lemma_step_frame(c, ss[0], chs[0], v);
        let c2 = sstep(c, ss[0], chs[0])->Ok_0;
        assert forall|n: int| 0 <= n < ss.drop_first().len() implies !st_writes(
            #[trigger] ss.drop_first()[n], v) by {
            assert(ss.drop_first()[n] == ss[n + 1]);
        }
        lemma_keep_own_t_gen(c2, ss.drop_first(), chs.drop_first(), v);
    }
}

/// The end of a filled slot's own reference leaves it unprotected.
pub proof fn lemma_end_unprot(c: Cfg, v: nat, ch: Ch)
    requires sstep(c, Stmt::End { v }, ch) is Ok,
    ensures
        (c.m.w is Some && is_own_w(get(c.env, v))) ==> !sstep(c, Stmt::End { v }, ch)->Ok_0.m.w->Some_0.protected,
        (c.m.t is Some && is_own_t(get(c.env, v))) ==> !sstep(c, Stmt::End { v }, ch)->Ok_0.m.t->Some_0.protected,
{
}

pub proof fn lemma_prot_closed_drop(body: Seq<Stmt>)
    requires prot_closed(body), body.len() > 0,
    ensures prot_closed(body.drop_first()),
{
    let b2 = body.drop_first();
    assert forall|i: int| 0 <= i < b2.len() && (#[trigger] b2[i] matches Stmt::Retag { g, .. }) && b2[
        i]->Retag_g.is_protected implies exists|j: int| #[trigger] ends_at(b2, i, j) by {
        assert(b2[i] == body[i + 1]);
        let j = choose|j: int| #[trigger] ends_at(body, i + 1, j);
        assert(b2[j - 1] == body[j]);
        assert forall|n: int| i < n < j - 1 implies !st_writes(#[trigger] b2[n], b2[i]->Retag_dst) by {
            assert(b2[n] == body[n + 1]);
        }
        assert(ends_at(b2, i, j - 1));
    }
}

/// A slot filled by a protected retag at the first step is unprotected after its end, so at
/// the body's return.
pub proof fn lemma_first_fill(c: Cfg, body: Seq<Stmt>, chs: Seq<Ch>)
    requires
        prot_closed(body),
        body.len() > 0,
        chs.len() == body.len(),
        run(c, body, chs) is Ok,
    ensures ({
        let c1 = sstep(c, body[0], chs[0])->Ok_0;
        let c2 = run(c, body, chs)->Ok_0;
        &&& (c.m.w is None && c1.m.w is Some) ==> !c2.m.w->Some_0.protected
        &&& (c.m.t is None && c1.m.t is Some) ==> !c2.m.t->Some_0.protected
    }),
{
    let st = body[0];
    let c1 = sstep(c, st, chs[0])->Ok_0;
    let rest = body.drop_first();
    let rch = chs.drop_first();
    let c2 = run(c, body, chs)->Ok_0;
    assert(run(c1, rest, rch) == run(c, body, chs));
    if (c.m.w is None && c1.m.w is Some) || (c.m.t is None && c1.m.t is Some) {
        // A keep fills `W` only, with an unprotected node, which stays so.
        if let Stmt::Keep { dst, src, node } = st {
            if c.m.w is None && c1.m.w is Some {
                lemma_w_stays_unprot(c1, rest, rch);
            }
        }
        // Otherwise only a retag fills a slot.
        if let Stmt::Retag { dst, src, g } = st {
            if let SPtr::Tag { w, t, own } = get(c.env, src) {
                if g.covers && !new_is_cell(g) {
                    lemma_proj_acc(c.m, w, t, false);
                }
            }
            if !g.is_protected {
                // The node is not protected, and stays so.
                if c.m.w is None && c1.m.w is Some {
                    lemma_w_stays_unprot(c1, rest, rch);
                }
                if c.m.t is None && c1.m.t is Some {
                    assert(false);
                }
            } else {
                assert(body[0] matches Stmt::Retag { g, .. } && body[0]->Retag_g.is_protected);
                let j = choose|j: int| #[trigger] ends_at(body, 0, j);
                let mid = rest.subrange(0, j - 1);
                let tail = rest.subrange(j - 1, rest.len() as int);
                assert(rest =~= mid + tail);
                let mch = rch.subrange(0, j - 1);
                let tch = rch.subrange(j - 1, rch.len() as int);
                assert(rch =~= mch + tch);
                lemma_run_append(c1, mid, tail, mch, tch);
                assert forall|n: int| 0 <= n < mid.len() implies !st_writes(#[trigger] mid[n], dst) by {
                    assert(mid[n] == body[n + 1]);
                }
                let c3 = run(c1, mid, mch)->Ok_0;
                assert(tail[0] == Stmt::End { v: dst });
                let c4 = sstep(c3, tail[0], tch[0])->Ok_0;
                assert(run(c3, tail, tch) == run(c4, tail.drop_first(), tch.drop_first()));
                lemma_end_unprot(c3, dst, tch[0]);
                if c.m.w is None && c1.m.w is Some {
                    assert(is_own_w(get(c1.env, dst)));
                    lemma_keep_own_w_gen(c1, mid, mch, dst);
                    lemma_w_filled_step(c3, tail[0], tch[0]);
                    lemma_w_stays_unprot(c4, tail.drop_first(), tch.drop_first());
                }
                if c.m.t is None && c1.m.t is Some {
                    assert(is_own_t(get(c1.env, dst)));
                    lemma_keep_own_t_gen(c1, mid, mch, dst);
                    lemma_step_slots(c3, tail[0], tch[0]);
                    lemma_t_stays_unprot(c4, tail.drop_first(), tch.drop_first());
                }
            }
        }
    }
}

/// `prot_closed` gives `body_unprot`.
pub proof fn lemma_prot_closed_run(c: Cfg, body: Seq<Stmt>, chs: Seq<Ch>)
    requires prot_closed(body), run(c, body, chs) is Ok, chs.len() == body.len(),
    ensures ({
        let c2 = run(c, body, chs)->Ok_0;
        &&& (c.m.w is None && c2.m.w is Some) ==> !c2.m.w->Some_0.protected
        &&& (c.m.t is None && c2.m.t is Some) ==> !c2.m.t->Some_0.protected
    }),
    decreases body.len(),
{
    if body.len() > 0 {
        let c1 = sstep(c, body[0], chs[0])->Ok_0;
        lemma_first_fill(c, body, chs);
        lemma_prot_closed_drop(body);
        lemma_prot_closed_run(c1, body.drop_first(), chs.drop_first());
        assert(run(c1, body.drop_first(), chs.drop_first()) == run(c, body, chs));
    }
}

pub proof fn lemma_prot_closed(body: Seq<Stmt>)
    requires prot_closed(body),
    ensures body_unprot(body),
{
    assert forall|c: Cfg, chs: Seq<Ch>| cinv(c) && chs.len() == body.len() && #[trigger] run(c,
        body, chs) is Ok implies ({
        let c2 = run(c, body, chs)->Ok_0;
        &&& (c.m.w is None && c2.m.w is Some) ==> !c2.m.w->Some_0.protected
        &&& (c.m.t is None && c2.m.t is Some) ==> !c2.m.t->Some_0.protected
    }) by {
        lemma_prot_closed_run(c, body, chs);
    }
}

/// **Stub soundness, at a placement the proof covered**, with the body's protectors
/// closed by its shape (`prot_closed`) instead of `body_unprot`.
pub proof fn theorem_stub_sound(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>,
    pre: Seq<Stmt>, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok(k, body, fresh),
        prot_closed(body),
        stmts_ok(cont, pv),
        chs.len() == pre.len() + call_body(k, body).len() + cont.len(),
        failed(run(init_cfg(), pre + (call_body(k, body) + cont), chs)),
        run(init_cfg(), pre, chs.subrange(0, pre.len() as int)) is Ok ==> ({
            let c = run(init_cfg(), pre, chs.subrange(0, pre.len() as int))->Ok_0;
            args_known(k, c) && (fresh ==> (c.m.w is None && c.m.t is None))
        }),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == pre.len() + call_stub(k).len() + cont.len() && kani_fails(
            #[trigger] run(init_cfg(), pre + (call_stub(k) + cont), chs2)),
{
    lemma_prot_closed(body);
    theorem_stub_sound_same(k, body, fresh, pv, pre, cont, chs);
}

} // verus!
