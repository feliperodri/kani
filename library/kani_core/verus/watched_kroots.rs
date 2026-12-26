// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The roots of a loop with a contract as the wrappers compute them, and why every head of one
//! loop execution uses the same roots.
//!
//! At each head of a loop with a contract, the wrappers compute the masks of the loop's roots
//! (`watched_aliasing_loop_roots`, `watched_aliasing_loop_root_tag`, `_root_ptr`, `_root_range`
//! and `_root_object` in `aliasing_watched.rs`) from three inputs: the codes in the roots' tag
//! locals, whether each root reaches the tracked byte, and the state of the slots (`kroots`). A
//! loop inside another one with a contract in the same function also keeps only the slots of the
//! enclosing loop's `inits` (`bound`). CBMC runs the head twice: in the base pass, where the state
//! is the snapshot's, and in the step pass, where it is the state the base pass left.
//!
//! The roots' codes and reaches are the same at both heads: the loop does not write the roots'
//! pointers. The slots the snapshot filled keep their tags, ancestors and trees along the base
//! pass, and the trees only grow (`kroot_keep`, `lemma_crun_i_keep`). So the masks of the two
//! heads agree on those slots (`lemma_kroots_keep`), the only bits the head and the latch read
//! (`lemma_khead_roots`, `lemma_klatch_roots`): the step pass's head and latch are the base pass's
//! (`lemma_kroots_step_head`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{WatchedSlot, fill_fn, WATCHED_OK, WATCHED_UNKNOWN_TAG};
use crate::watched_kspec::*;
use crate::watched_kcompose::lemma_m6_bit6;
use crate::watched_kwild::*;
use crate::watched_kloop::*;
use crate::watched_kloopr::lemma_kfw_fill;
use crate::watched_kinst::*;
use crate::watched_kcontract::*;
use crate::watched_kbook::*;
use crate::watched_kint::*;
use crate::watched_kloopr::lemma_bits6_zero;
use crate::watched_kintev::{lemma_kaccess_i_keep, lemma_kend_keep_i};
use crate::watched_kinth::kue;
use crate::watched_kcompose::kpick;
use crate::watched_kcontract6r::klatch_u;
use crate::watched_kdfccr::{kroots_agree, lemma_khead_roots, lemma_klatch_roots};

verus! {

// =============================================================================================
// The roots' masks
// =============================================================================================

/// One root of a loop at a head, as the compiler's `LoopRoots` gives it and the wrappers evaluate
/// it. A pointer the loop does not write (`object` false): `code` is its tag local's code, and
/// `reaches` whether its accesses reach the tracked byte (for `watched_aliasing_loop_root_ptr`, the
/// pointer points into the tracked object; for `watched_aliasing_loop_root_range`, its pointee
/// covers the tracked byte; for `watched_aliasing_loop_root_tag`, always). Or the objects the loop
/// accesses directly (`object` true, `watched_aliasing_loop_root_object`), with whether they
/// cover the tracked byte (`reaches`). `is_write`: the loop may write through it. `exact`: every use
/// of it is an access inside its pointee, through the pointer or reborrows of such places (the
/// compiler's flag), so a write through it is local only to the slots on its path.
pub struct KRoot {
    pub object: bool,
    pub code: u8,
    pub reaches: bool,
    pub is_write: bool,
    pub exact: bool,
}

/// The masks (`common`, `writers`, `actives`, `inits`) after root `r`, from `m` before it:
/// `watched_aliasing_loop_root_tag` and `watched_aliasing_loop_root_object`.
pub open spec fn kroot_step(s: KState, m: (u8, u8, u8, u8), r: KRoot) -> (u8, u8, u8, u8) {
    if !r.reaches {
        m
    } else if r.object {
        if r.is_write {
            (0u8, 0u8, 63u8, m.3)
        } else {
            (0u8, m.1, m.2, m.3)
        }
    } else if r.code == 0xFFu8 || r.code == 0xF0u8 {
        m
    } else {
        let below = kroot_below(s, r.code);
        if below > 63u8 {
            (0u8, 0u8, 63u8, 63u8)
        } else {
            let actives = if r.exact {
                below
            } else if r.code == 0u8 || r.code == 0x80u8 {
                63u8
            } else {
                kholders(s, below)
            };
            if r.is_write {
                (m.0 & below, m.1 & below, m.2 | actives, m.3 | below)
            } else {
                (m.0 & below, m.1, m.2, m.3 | below)
            }
        }
    }
}

/// The masks after the roots `roots`, from `m`.
pub open spec fn kroots_from(s: KState, m: (u8, u8, u8, u8), roots: Seq<KRoot>) -> (u8, u8, u8, u8)
    decreases roots.len(),
{
    if roots.len() == 0 {
        m
    } else {
        kroot_step(s, kroots_from(s, m, roots.drop_last()), roots.last())
    }
}

/// The masks a head computes in state `s` (`watched_aliasing_loop_roots(all)`, the roots, and
/// `watched_aliasing_loop_head`'s bound by the enclosing loop's `inits`, 63 when there is none).
pub open spec fn kroots(s: KState, all: bool, roots: Seq<KRoot>, bound: u8) -> (u8, u8, u8, u8) {
    let m = kroots_from(
        s,
        if all {
            (0u8, 0u8, 63u8, 63u8)
        } else {
            (63u8, 63u8, 0u8, 0u8)
        },
        roots,
    );
    (m.0, m.1, m.2, m.3 & bound)
}

// =============================================================================================
// What the masks read
// =============================================================================================

/// The slots `e` filled stay filled in `x` with their ancestors and trees, and the trees only grow.
pub open spec fn kroot_keep(e: KState, x: KState) -> bool {
    &&& forall|j: int|
        0 <= j < 6 && #[trigger] kslot(e, j).chosen ==> kslot(x, j).chosen && kslot(x, j).anc
            == kslot(e, j).anc && kslot(x, j).tree == kslot(e, j).tree
    &&& e.tree_count <= x.tree_count
}

/// A root's code in `e`: a constant, or a code that names only slots `e` filled, of a tree that
/// exists (no tree but the allocation's own while `e` has no wildcard tree).
pub open spec fn kroot_code_ok(e: KState, c: u8) -> bool {
    ||| c > 0xCDu8
    ||| (c >= 0xC0u8 || (c & 63u8) & !kchosen(e) == 0u8) && (e.tree_count == 0 ==> ktree_of(e, c)
        == 0)
}

/// Every root's code is one `e` can have.
pub open spec fn kroots_ok(e: KState, roots: Seq<KRoot>) -> bool {
    forall|q: int|
        0 <= q < roots.len() && !(#[trigger] roots[q]).object ==> kroot_code_ok(e, roots[q].code)
}

pub proof fn lemma_kroot_keep_refl(s: KState)
    ensures
        kroot_keep(s, s),
{
}

pub proof fn lemma_kroot_keep_trans(s1: KState, s2: KState, s3: KState)
    requires
        kroot_keep(s1, s2),
        kroot_keep(s2, s3),
    ensures
        kroot_keep(s1, s3),
{
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(s1, j).chosen implies kslot(s3, j).chosen
        && kslot(s3, j).anc == kslot(s1, j).anc && kslot(s3, j).tree == kslot(s1, j).tree by {
        assert(kslot(s2, j).chosen);
    }
}

/// A slot of a code that names only filled slots is filled.
proof fn lemma_code_slot(e: KState, b: u8, j: int)
    requires
        0 <= j < 6,
        b & !kchosen(e) == 0u8,
        b & kbit(j) != 0u8,
    ensures
        kslot(e, j).chosen,
{
    lemma_kmasks_j(e, j);
    let c = kchosen(e);
    let k = kbit(j);
    assert(b & !c == 0u8 && b & k != 0u8 ==> c & k != 0u8) by (bit_vector);
}

/// The tree of the slots of a code that names only filled slots is the same in `x`.
proof fn lemma_kslot_tree_keep(e: KState, x: KState, b: u8)
    requires
        kroot_keep(e, x),
        b & !kchosen(e) == 0u8,
        b != 0u8,
        b < 64u8,
    ensures
        kslot_tree(x, b) == kslot_tree(e, b),
{
    if b & 1 != 0 {
        lemma_code_slot(e, b, 0);
        assert(kslot(e, 0).chosen);
    } else if b & 2 != 0 {
        lemma_code_slot(e, b, 1);
        assert(kslot(e, 1).chosen);
    } else if b & 4 != 0 {
        lemma_code_slot(e, b, 2);
        assert(kslot(e, 2).chosen);
    } else if b & 8 != 0 {
        lemma_code_slot(e, b, 3);
        assert(kslot(e, 3).chosen);
    } else if b & 16 != 0 {
        lemma_code_slot(e, b, 4);
        assert(kslot(e, 4).chosen);
    } else {
        assert(b & 1 == 0 && b & 2 == 0 && b & 4 == 0 && b & 8 == 0 && b & 16 == 0 && b != 0
            && b < 64 ==> b & 32 != 0) by (bit_vector);
        lemma_code_slot(e, b, 5);
        assert(kslot(e, 5).chosen);
    }
}

/// A root's `below` is the same in `x` as in `e`.
pub proof fn lemma_kroot_below_keep(e: KState, x: KState, c: u8)
    requires
        kroot_keep(e, x),
        kroot_code_ok(e, c),
    ensures
        kroot_below(x, c) == kroot_below(e, c),
{
    if c <= 0xCDu8 {
        if c < 0xC0u8 && c & 63u8 != 0u8 {
            assert((c & 63u8) < 64u8) by (bit_vector);
            lemma_kslot_tree_keep(e, x, c & 63u8);
        }
        assert(ktree_of(x, c) == ktree_of(e, c));
    }
}

/// The holders of `b` in `x` and in `e` agree on the slots `e` filled.
pub proof fn lemma_kholders_keep(e: KState, x: KState, b: u8)
    requires
        kroot_keep(e, x),
    ensures
        kroots_agree(e, kholders(x, b), kholders(e, b)),
{
    lemma_m6_bit6(x.w.chosen && x.w.anc & b != 0, x.t.chosen && x.t.anc & b != 0, x.e1.chosen
        && x.e1.anc & b != 0, x.e2.chosen && x.e2.anc & b != 0, x.e3.chosen && x.e3.anc & b != 0,
        x.e4.chosen && x.e4.anc & b != 0);
    lemma_m6_bit6(e.w.chosen && e.w.anc & b != 0, e.t.chosen && e.t.anc & b != 0, e.e1.chosen
        && e.e1.anc & b != 0, e.e2.chosen && e.e2.anc & b != 0, e.e3.chosen && e.e3.anc & b != 0,
        e.e4.chosen && e.e4.anc & b != 0);
    assert(e.w.chosen ==> kslot(e, 0).chosen);
    assert(e.t.chosen ==> kslot(e, 1).chosen);
    assert(e.e1.chosen ==> kslot(e, 2).chosen);
    assert(e.e2.chosen ==> kslot(e, 3).chosen);
    assert(e.e3.chosen ==> kslot(e, 4).chosen);
    assert(e.e4.chosen ==> kslot(e, 5).chosen);
}

/// Masks that agree on the slots `e` filled agree after an or.
proof fn lemma_agree_or(e: KState, a1: u8, a2: u8, b1: u8, b2: u8)
    requires
        kroots_agree(e, a1, a2),
        kroots_agree(e, b1, b2),
    ensures
        kroots_agree(e, a1 | b1, a2 | b2),
{
    assert(forall|k: u8| ((a1 | b1) & k != 0) == ((a1 & k != 0) || (b1 & k != 0))) by (bit_vector);
    assert(forall|k: u8| ((a2 | b2) & k != 0) == ((a2 & k != 0) || (b2 & k != 0))) by (bit_vector);
}

/// One root, from masks that agree as `kroots_from` needs.
proof fn lemma_kroot_step_keep(e: KState, x: KState, m1: (u8, u8, u8, u8), m2: (u8, u8, u8, u8),
    r: KRoot)
    requires
        kroot_keep(e, x),
        !r.object ==> kroot_code_ok(e, r.code),
        m1.0 == m2.0 && m1.1 == m2.1 && m1.3 == m2.3,
        kroots_agree(e, m1.2, m2.2),
    ensures
        kroot_step(x, m1, r).0 == kroot_step(e, m2, r).0,
        kroot_step(x, m1, r).1 == kroot_step(e, m2, r).1,
        kroot_step(x, m1, r).3 == kroot_step(e, m2, r).3,
        kroots_agree(e, kroot_step(x, m1, r).2, kroot_step(e, m2, r).2),
{
    if r.reaches && !r.object && r.code != 0xFFu8 && r.code != 0xF0u8 {
        lemma_kroot_below_keep(e, x, r.code);
        let below = kroot_below(e, r.code);
        if below <= 63u8 && r.is_write && r.exact {
            lemma_agree_or(e, m1.2, m2.2, below, below);
        } else if below <= 63u8 && r.is_write && r.code != 0u8 && r.code != 0x80u8 {
            lemma_kholders_keep(e, x, below);
            lemma_agree_or(e, m1.2, m2.2, kholders(x, below), kholders(e, below));
        } else if below <= 63u8 && r.is_write {
            lemma_agree_or(e, m1.2, m2.2, 63u8, 63u8);
        }
    }
}

/// The roots, from masks that agree.
pub proof fn lemma_kroots_from_keep(e: KState, x: KState, m1: (u8, u8, u8, u8),
    m2: (u8, u8, u8, u8), roots: Seq<KRoot>)
    requires
        kroot_keep(e, x),
        kroots_ok(e, roots),
        m1.0 == m2.0 && m1.1 == m2.1 && m1.3 == m2.3,
        kroots_agree(e, m1.2, m2.2),
    ensures
        kroots_from(x, m1, roots).0 == kroots_from(e, m2, roots).0,
        kroots_from(x, m1, roots).1 == kroots_from(e, m2, roots).1,
        kroots_from(x, m1, roots).3 == kroots_from(e, m2, roots).3,
        kroots_agree(e, kroots_from(x, m1, roots).2, kroots_from(e, m2, roots).2),
    decreases roots.len(),
{
    if roots.len() > 0 {
        let rest = roots.drop_last();
        assert forall|q: int| 0 <= q < rest.len() && !(#[trigger] rest[q]).object implies
            kroot_code_ok(e, rest[q].code) by {
            assert(rest[q] == roots[q]);
        }
        lemma_kroots_from_keep(e, x, m1, m2, rest);
        assert(!roots.last().object ==> kroot_code_ok(e, roots.last().code)) by {
            assert(roots.last() == roots[roots.len() - 1]);
        }
        lemma_kroot_step_keep(e, x, kroots_from(x, m1, rest), kroots_from(e, m2, rest),
            roots.last());
    }
}

/// The masks of a head in `x` agree with those in `e` on the slots `e` filled.
pub proof fn lemma_kroots_keep(e: KState, x: KState, all: bool, roots: Seq<KRoot>, bound: u8)
    requires
        kroot_keep(e, x),
        kroots_ok(e, roots),
    ensures
        kroots_agree(e, kroots(x, all, roots, bound).0, kroots(e, all, roots, bound).0),
        kroots_agree(e, kroots(x, all, roots, bound).1, kroots(e, all, roots, bound).1),
        kroots_agree(e, kroots(x, all, roots, bound).2, kroots(e, all, roots, bound).2),
        kroots_agree(e, kroots(x, all, roots, bound).3, kroots(e, all, roots, bound).3),
{
    let m0: (u8, u8, u8, u8) = if all {
        (0u8, 0u8, 63u8, 63u8)
    } else {
        (63u8, 63u8, 0u8, 0u8)
    };
    lemma_kroots_from_keep(e, x, m0, m0, roots);
}

/// The code the check gives a tag of the instance's (`ccode_rel`, as `crel_i` has it for every
/// tag) is one the check's state can have as a root's code: it names only filled slots, and no
/// tree while there is none, as the instance's code (`xtag_ok`).
pub proof fn lemma_ccode_root_ok(sc: KState, cc: u8, sk: KState, ck: u8)
    requires
        ccode_rel(sc, cc, sk, ck),
        sk.tree_count == sc.tree_count,
        cc <= 0xCDu8 && ktree_of(sc, cc) != 0 ==> 1 <= ktree_of(sc, cc) <= sc.tree_count,
    ensures
        kroot_code_ok(sk, ck),
{
    if ck != WATCHED_UNKNOWN_TAG && ck < 0xC0u8 {
        let b = ck & 63u8;
        let c = kchosen(sk);
        assert forall|j: int| 0 <= j < 6 implies (b & !c) & #[trigger] kbit(j) == 0u8 by {
            lemma_kmasks_j(sk, j);
            let k = kbit(j);
            assert(kbelow(ck) == b);
            if b & k != 0u8 {
                assert(kslot(sk, j).chosen);
            }
            assert(k == 1u8 || k == 2u8 || k == 4u8 || k == 8u8 || k == 16u8 || k == 32u8);
            assert((b & k != 0u8 ==> c & k != 0u8) ==> (b & !c) & k == 0u8) by (bit_vector)
                requires
                    k == 1u8 || k == 2u8 || k == 4u8 || k == 8u8 || k == 16u8 || k == 32u8,
            ;
        }
        lemma_m6_bit6(sk.w.chosen, sk.t.chosen, sk.e1.chosen, sk.e2.chosen, sk.e3.chosen,
            sk.e4.chosen);
        assert((ck & 63u8) < 64u8) by (bit_vector);
        assert((b & !c) < 64u8) by (bit_vector)
            requires
                b < 64u8,
        ;
        lemma_bits6_zero(b & !c);
    }
}

// =============================================================================================
// What the check's steps keep
// =============================================================================================

/// Every slot keeps its place and the trees do not shrink.
proof fn lemma_kroot_keep_place(s: KState, s2: KState)
    requires
        forall|j: int| 0 <= j < 6 ==> #[trigger] kslot_place(kslot(s, j), kslot(s2, j)),
        s.tree_count <= s2.tree_count,
    ensures
        kroot_keep(s, s2),
{
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(s, j).chosen implies kslot(s2, j).chosen
        && kslot(s2, j).anc == kslot(s, j).anc && kslot(s2, j).tree == kslot(s, j).tree by {
        assert(kslot_place(kslot(s, j), kslot(s2, j)));
    }
}

/// An access keeps the places.
proof fn lemma_kaccess_root_keep(s: KState, c: u8, wr: bool)
    ensures
        kroot_keep(s, kaccess(s, c, wr, true).1),
{
    let s2 = kaccess(s, c, wr, true).1;
    lemma_kaccess_i_keep(s, c, wr);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kslot_place(kslot(s, j), kslot(s2, j)) by {
        lemma_kplace_j(s, s2, j);
    }
    lemma_kroot_keep_place(s, s2);
}

/// A protector end keeps the places.
proof fn lemma_kend_root_keep(s: KState, c: u8)
    ensures
        kroot_keep(s, kend(s, c).1),
{
    if !s.lost {
        assert forall|j: int| 0 <= j < 6 implies #[trigger] kslot_place(kslot(s, j), kslot(kend(s,
            c).1, j)) by {
            lemma_kend_keep_i(s, c, j);
        }
        lemma_kend_keep_i(s, c, 0);
        lemma_kroot_keep_place(s, kend(s, c).1);
    } else {
        lemma_kroot_keep_refl(s);
    }
}

/// A new tree is made only while fewer than 13 exist.
proof fn lemma_xnb_grow(d: XDrv, p: TPtr, g: Retag, ch: u8)
    ensures
        xpl(d, p, g, ch).grow ==> d.s.tree_count < 13,
        xs2(d, p, g, ch).tree_count == if xpl(d, p, g, ch).grow {
            (d.s.tree_count + 1) as u8
        } else {
            d.s.tree_count
        },
{
}

/// A new borrow fills only free slots, and the trees only grow.
#[verifier::spinoff_prover]
proof fn lemma_xnb_root_keep(d: XDrv, p: TPtr, g: Retag, ch: u8)
    ensures
        kroot_keep(d.s, xs2(d, p, g, ch)),
{
    hide(xs2);
    hide(xpl);
    let pl = xpl(d, p, g, ch);
    let s2 = xs2(d, p, g, ch);
    lemma_xnb_picks(d, p, g, ch);
    lemma_xnb_grow(d, p, g, ch);
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(d.s, j).chosen implies kslot(s2, j).chosen
        && kslot(s2, j).anc == kslot(d.s, j).anc && kslot(s2, j).tree == kslot(d.s, j).tree by {
        assert(!kpick(pl, j));
        lemma_xnb_fill(d, p, g, ch, j);
    }
}

/// An access: the code's access.
proof fn lemma_cnext_access_keep(chk: spec_fn(nat) -> u8, d: XDrv, q: TPtr, wr: bool)
    ensures
        kroot_keep(d.s, xnext_i(chk, d, TEv::Access(q, wr)).1.s),
{
    lemma_kaccess_root_keep(d.s, xtag(d, q), wr);
}

/// A deallocation: the code's.
proof fn lemma_cnext_dealloc_keep(chk: spec_fn(nat) -> u8, d: XDrv, q: TPtr)
    ensures
        kroot_keep(d.s, xnext_i(chk, d, TEv::Dealloc(q)).1.s),
{
    lemma_kdealloc_kshape(d.s, xtag(d, q), true);
}

/// An exposure: only exposure flags change.
proof fn lemma_cnext_expose_keep(chk: spec_fn(nat) -> u8, d: XDrv, q: TPtr)
    ensures
        kroot_keep(d.s, xnext_i(chk, d, TEv::Expose(q)).1.s),
{
    lemma_kexpose_bx(d.s, xtag(d, q), true);
}

/// A protector end, with `many_exposed` set while it runs.
proof fn lemma_cnext_end_keep(chk: spec_fn(nat) -> u8, d: XDrv, t: nat)
    ensures
        kroot_keep(d.s, xnext_i(chk, d, TEv::EndProt(t)).1.s),
{
    if t < d.tags.len() {
        let s1 = KState { many_exposed: true, ..d.s };
        lemma_kend_root_keep(s1, d.tags[t as int]);
    } else {
        lemma_kroot_keep_refl(d.s);
    }
}

/// A retag: the read access where it covers the tracked byte, then the new borrow.
#[verifier::spinoff_prover]
proof fn lemma_cnext_retag_keep(chk: spec_fn(nat) -> u8, d: XDrv, q: TPtr, g: Retag)
    ensures
        kroot_keep(d.s, xnext_i(chk, d, TEv::Retag(q, g)).1.s),
{
    let tag = xtag(d, q);
    let rd = if g.covers && !new_is_cell(g) {
        kaccess(d.s, tag, false, true)
    } else {
        (WATCHED_OK, d.s)
    };
    if g.covers && !new_is_cell(g) {
        lemma_kaccess_root_keep(d.s, tag, false);
    } else {
        lemma_kroot_keep_refl(d.s);
    }
    let dd = XDrv { s: rd.1, ..d };
    let ch = chk(d.tags.len() as nat);
    lemma_xnb_root_keep(dd, q, g, ch);
    lemma_kroot_keep_trans(d.s, rd.1, xs2(dd, q, g, ch));
    assert(xnext(chk, d, TEv::Retag(q, g)).1.s == xs2(dd, q, g, ch));
}

/// A step of the check after a loop head keeps the places of the filled slots.
pub proof fn lemma_cnext_i_keep(chk: spec_fn(nat) -> u8, d: XDrv, ev: TEv, rs: bool)
    ensures
        kroot_keep(d.s, cnext_i(chk, d, ev, rs).1.s),
{
    hide(xnext_i);
    let dr = if rs {
        creset(d, ev)
    } else {
        d
    };
    assert(dr.s == d.s);
    assert(cnext_i(chk, d, ev, rs).1.s == xnext_i(chk, dr, ev).1.s);
    match ev {
        TEv::EndProt(t) => lemma_cnext_end_keep(chk, dr, t),
        TEv::Retag(q, g) => lemma_cnext_retag_keep(chk, dr, q, g),
        TEv::Access(q, wr) => lemma_cnext_access_keep(chk, dr, q, wr),
        TEv::Dealloc(q) => lemma_cnext_dealloc_keep(chk, dr, q),
        TEv::Expose(q) => lemma_cnext_expose_keep(chk, dr, q),
    }
}

/// The check's run after a loop head keeps the places of the slots filled where it starts.
pub proof fn lemma_crun_i_keep(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, l: int, rs: Seq<bool>,
    d0: XDrv, n: nat)
    ensures
        kroot_keep(d0.s, crun_i(chk, evs, l, rs, d0, n).s),
    decreases n,
{
    if n == 0 {
        lemma_kroot_keep_refl(d0.s);
    } else {
        let d = crun_i(chk, evs, l, rs, d0, (n - 1) as nat);
        lemma_crun_i_keep(chk, evs, l, rs, d0, (n - 1) as nat);
        lemma_cnext_i_keep(chk, d, evs[l + n - 1], rs[n - 1]);
        lemma_kroot_keep_trans(d0.s, d.s, crun_i(chk, evs, l, rs, d0, n).s);
    }
}

// =============================================================================================
// The step pass's head and latch
// =============================================================================================

/// The step pass computes the roots in the state the base pass left: `x`, reached from the base
/// pass's head `kue(de)` by the check's steps over the first iteration. Its head and its latch
/// check are those of the roots the base pass computed in the snapshot `de`.
pub proof fn lemma_kroots_step_head(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, l: int, rs: Seq<bool>,
    de: XDrv, n: nat, all: bool, roots: Seq<KRoot>, bound: u8, vv: u8, va: u8, vf: u8, vc: u8,
    vi: u8, vu: bool, s: KState, usi: Seq<(nat, bool)>)
    requires
        kroots_ok(de.s, roots),
    ensures
        ({
            let x = crun_i(chk, evs, l, rs, kue(de), n);
            let r = kroots(x.s, all, roots, bound);
            let q = kroots(de.s, all, roots, bound);
            &&& khead(de.s, r.0, r.1, r.2, r.3, vv, va, vf, vc, vi, vu) == khead(de.s, q.0, q.1,
                q.2, q.3, vv, va, vf, vc, vi, vu)
            &&& klatch_u(s, de.s, de.tags, usi, r.0, r.1, r.2, r.3) == klatch_u(s, de.s, de.tags,
                usi, q.0, q.1, q.2, q.3)
        }),
{
    let x = crun_i(chk, evs, l, rs, kue(de), n);
    assert(kroot_keep(de.s, kue(de).s));
    lemma_crun_i_keep(chk, evs, l, rs, kue(de), n);
    lemma_kroot_keep_trans(de.s, kue(de).s, x.s);
    lemma_kroots_keep(de.s, x.s, all, roots, bound);
    let r = kroots(x.s, all, roots, bound);
    let q = kroots(de.s, all, roots, bound);
    lemma_khead_roots(de.s, r, q, vv, va, vf, vc, vi, vu);
    lemma_klatch_roots(s, de.s, de.tags, usi, r, q);
}

} // verus!
