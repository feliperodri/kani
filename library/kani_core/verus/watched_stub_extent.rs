// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Allocation extents at a footprint stub's call. The stub theorem is about the aliasing checks'
//! events; whether the function's own accesses and pointer offsets stay inside its allocations is
//! what Kani's other checks decide in the body, and the stub runs no body. So the stub checks that
//! each range of the footprint lies inside its source's allocation (the proof assumes it), and,
//! where the gate is lifted, that the call's pointers into one allocation are aligned and, with
//! the ranges, cover bytes inside it. With one such pointer, the proof's separate call gave it an
//! allocation that starts at it and ends with its pointee or its last range. With several, they
//! are pointers the generated pointer harness makes, and those bytes, widened at both ends to the
//! pointers' largest alignment, fit in the harness's window, which it runs at either end of its
//! buffer.
//!
//! This file proves what those checks give. Positions are relative to the start of the bytes the
//! pointers and the ranges cover (`0..u`). The function's run is a sequence of operations in those
//! positions (`ExOp`), the same in every allocation and at every address with the same residues
//! modulo the pointers' alignments. A run that leaves the caller's allocation leaves every
//! allocation that starts no earlier, or every one that ends no later (`theorem_ex_side`). The
//! separate call's allocation, `0..u`, is both (`theorem_ex_tight`); every execution of the proof
//! with the harness's own pointers has such an allocation, and one of them has the caller's values
//! (a hypothesis on the harness), so a proof that passes covers the caller (`theorem_ex_own`). With
//! several pointers, two placements of the generated harness exist for every caller the checks
//! admit, each aligned as the caller's pointers are and with the footprint's ranges inside its
//! allocation: one whose allocation starts no earlier than the caller's, and one whose allocation
//! ends no later (`theorem_ex_placements`), so a proof that passes at every placement passes at the
//! caller (`theorem_ex_covered`). Kani's memory predicates are the only way the run sees where its
//! allocation ends: a query either gets the caller's answer at those placements or reaches
//! outside the window or the allocation at one of them, which voids the proof
//! (`theorem_ex_queries`).

#![allow(unused_imports)]

use vstd::arithmetic::div_mod::{
    lemma_fundamental_div_mod, lemma_mod_multiples_basic, lemma_mod_multiples_vanish,
};
use vstd::prelude::*;

verus! {

/// An operation of the function that its allocation's extent can make undefined behavior: an
/// access of bytes `lo..hi`, or a pointer computed at `at` (an in-bounds offset: it must lie in the
/// allocation or one past its end).
pub enum ExOp {
    Access { lo: int, hi: int },
    Offset { at: int },
}

/// `op` leaves an allocation that starts at `a`, on its left.
pub open spec fn ex_left(op: ExOp, a: int) -> bool {
    match op {
        ExOp::Access { lo, hi } => lo < hi && lo < a,
        ExOp::Offset { at } => at < a,
    }
}

/// `op` leaves an allocation that ends at `b`, on its right.
pub open spec fn ex_right(op: ExOp, b: int) -> bool {
    match op {
        ExOp::Access { lo, hi } => lo < hi && hi > b,
        ExOp::Offset { at } => at > b,
    }
}

/// `op` is undefined behavior in the allocation `a..b`.
pub open spec fn ex_bad(op: ExOp, a: int, b: int) -> bool {
    ex_left(op, a) || ex_right(op, b)
}

/// The run `ops` is undefined behavior in the allocation `a..b`: one of its operations is (the
/// first such ends the run, so this is whether the run fails there).
pub open spec fn ex_ub(ops: Seq<ExOp>, a: int, b: int) -> bool {
    exists|i: int| 0 <= i < ops.len() && ex_bad(#[trigger] ops[i], a, b)
}

/// **Per side.** A run that leaves the caller's allocation `a..b` leaves every allocation that starts
/// no earlier (`a_l >= a`) or every one that ends no later (`b_r <= b`): one of the two, whatever
/// their other ends.
pub proof fn theorem_ex_side(ops: Seq<ExOp>, a: int, b: int, a_l: int, b_l: int, a_r: int,
    b_r: int)
    requires
        ex_ub(ops, a, b),
        a_l >= a,
        b_r <= b,
    ensures
        ex_ub(ops, a_l, b_l) || ex_ub(ops, a_r, b_r),
{
    let i = choose|i: int| 0 <= i < ops.len() && ex_bad(#[trigger] ops[i], a, b);
    if ex_left(ops[i], a) {
        assert(ex_left(ops[i], a_l));
        assert(ex_bad(ops[i], a_l, b_l));
    } else {
        assert(ex_right(ops[i], b_r));
        assert(ex_bad(ops[i], a_r, b_r));
    }
}

/// The generated pointer harness: a buffer of `bsz` bytes at an address that is a multiple of 16,
/// its window of `n` bytes at offset `s` (its start or its end), and the call's pointers into it
/// placed with the start of what they cover at `g` in the window, all of it (`0..u`) inside the
/// window. In positions relative to that start, the buffer is `-(s + g) .. bsz - (s + g)`.
pub open spec fn gen_place(bsz: int, n: int, s: int, g: int, u: int) -> bool {
    &&& bsz % 16 == 0
    &&& 0 <= u && u <= n && n <= bsz
    &&& s == 0 || s == bsz - n
    &&& 0 <= g && g + u <= n
}

/// The pointers, at `d[i]` from the start with alignment `al[i]`, are aligned when that start is at
/// the address `x`.
pub open spec fn ex_aligned(x: int, d: Seq<int>, al: Seq<int>) -> bool {
    forall|i: int| 0 <= i < d.len() ==> (x + #[trigger] d[i]) % al[i] == 0
}

/// The alignments: each is positive and divides `amax`, which divides 16.
pub open spec fn ex_aligns(al: Seq<int>, amax: int) -> bool {
    &&& amax > 0 && 16int % amax == 0
    &&& forall|i: int| 0 <= i < al.len() ==> #[trigger] al[i] > 0 && amax % al[i] == 0
}

/// Residues: `x + m * q` and `x` agree modulo `m`.
pub proof fn lemma_mod_shift(x: int, q: int, m: int)
    requires
        m > 0,
    ensures
        (x + m * q) % m == x % m,
{
    lemma_mod_multiples_vanish(q, x, m);
}

/// Multiples of `m` differ by one, and add up to one.
pub proof fn lemma_mod_sub(x: int, y: int, m: int)
    requires
        m > 0,
        x % m == 0,
        y % m == 0,
    ensures
        (x - y) % m == 0,
        (x + y) % m == 0,
{
    lemma_fundamental_div_mod(x, m);
    lemma_fundamental_div_mod(y, m);
    assert(x - y == (x / m - y / m) * m && x + y == (x / m + y / m) * m) by (nonlinear_arith)
        requires
            x == m * (x / m),
            y == m * (y / m),
    ;
    lemma_mod_multiples_basic(x / m - y / m, m);
    lemma_mod_multiples_basic(x / m + y / m, m);
}

/// A multiple of `amax` is one of each alignment that divides it.
pub proof fn lemma_mod_divides(x: int, amax: int, al: int)
    requires
        amax > 0,
        al > 0,
        amax % al == 0,
        x % amax == 0,
    ensures
        x % al == 0,
{
    lemma_fundamental_div_mod(x, amax);
    lemma_fundamental_div_mod(amax, al);
    assert(x == ((x / amax) * (amax / al)) * al) by (nonlinear_arith)
        requires
            x == amax * (x / amax),
            amax == al * (amax / al),
    ;
    lemma_mod_multiples_basic((x / amax) * (amax / al), al);
}

/// The pointers are aligned at `y` when they are at `x` and `y` differs from `x` by a multiple of
/// `amax`.
pub proof fn lemma_ex_aligned_shift(x: int, y: int, d: Seq<int>, al: Seq<int>, amax: int)
    requires
        ex_aligned(x, d, al),
        ex_aligns(al, amax),
        d.len() == al.len(),
        (y - x) % amax == 0,
    ensures
        ex_aligned(y, d, al),
{
    assert forall|i: int| 0 <= i < d.len() implies (y + #[trigger] d[i]) % al[i] == 0 by {
        assert(al[i] > 0 && amax % al[i] == 0);
        assert((x + d[i]) % al[i] == 0);
        lemma_mod_divides(y - x, amax, al[i]);
        lemma_fundamental_div_mod(y - x, al[i]);
        lemma_mod_shift(x + d[i], (y - x) / al[i], al[i]);
        assert(x + d[i] + al[i] * ((y - x) / al[i]) == y + d[i]);
    }
}

/// **The two placements.** At a caller whose pointers into an allocation `a..b` are aligned (the
/// start of what they and the footprint's ranges cover, `0..u`, at the address `addr`), where the
/// stub's checks pass, with `c` and `k` the bytes that widen `0..u` to multiples of `amax` at both
/// ends (`-c..u + k` lies in `a..b` and fits in the window `n`), the generated harness has a
/// placement with its window at the buffer's start whose allocation starts no earlier than the
/// caller's, and one with its window at the buffer's end whose allocation ends no later, each
/// aligned as the caller's pointers are. The footprint's ranges, inside `0..u`, are inside both
/// allocations, so the proof's assumption that they lie in their sources' allocations cuts neither.
pub proof fn theorem_ex_placements(
    a: int,
    b: int,
    u: int,
    addr: int,
    c: int,
    k: int,
    amax: int,
    d: Seq<int>,
    al: Seq<int>,
    bsz: int,
    base: int,
    n: int,
)
    requires
        ex_aligns(al, amax),
        d.len() == al.len(),
        ex_aligned(addr, d, al),
        0 <= c < amax && (addr - c) % amax == 0,
        0 <= k < amax && (addr + u + k) % amax == 0,
        0 <= u,
        a <= -c,
        u + k <= b,
        c + u + k <= n,
        n <= bsz,
        bsz % 16 == 0,
        base % 16 == 0,
    ensures
        gen_place(bsz, n, 0, c, u),
        ex_aligned(base + c, d, al),
        -c >= a,
        -c <= 0 && u <= bsz - c,
        gen_place(bsz, n, bsz - n, n - u - k, u),
        ex_aligned(base + bsz - u - k, d, al),
        u + k <= b,
        -(bsz - u - k) <= 0 && u <= u + k,
{
    // `amax` divides 16, which divides the buffer's address and its size.
    lemma_mod_divides(base, 16, amax);
    lemma_mod_divides(bsz, 16, amax);
    // Left: the start at `base + c`, which differs from `addr` by `base - (addr - c)`.
    lemma_mod_sub(base, addr - c, amax);
    assert(base - (addr - c) == (base + c) - addr);
    lemma_ex_aligned_shift(addr, base + c, d, al, amax);
    // Right: the start at `base + bsz - u - k`, which differs from `addr` by
    // `(base + bsz) - (addr + u + k)`.
    lemma_mod_sub(base, bsz, amax);
    lemma_mod_sub(base + bsz, addr + u + k, amax);
    assert((base + bsz) - (addr + u + k) == (base + bsz - u - k) - addr);
    lemma_ex_aligned_shift(addr, base + bsz - u - k, d, al, amax);
}

/// The run `ops` is undefined behavior at the harness's placement with its window at `s` and the
/// start of what the pointers cover at `g` in it: in positions relative to that start, its buffer
/// is `-(s + g) .. bsz - (s + g)`.
pub open spec fn gen_ub(ops: Seq<ExOp>, bsz: int, s: int, g: int) -> bool {
    ex_ub(ops, -(s + g), bsz - (s + g))
}

/// **The extent check covers the caller.** Where the stub's checks pass at a caller (as in
/// `theorem_ex_placements`), and the function's run `ops` is the same at the caller and at the
/// harness's placements, a run that is undefined behavior in the caller's allocation is undefined
/// behavior in the allocation of one of the two placements: a proof that passes at every placement
/// of the generated harness passes at the caller.
pub proof fn theorem_ex_covered(
    ops: Seq<ExOp>,
    a: int,
    b: int,
    u: int,
    addr: int,
    c: int,
    k: int,
    amax: int,
    d: Seq<int>,
    al: Seq<int>,
    bsz: int,
    base: int,
    n: int,
)
    requires
        ex_aligns(al, amax),
        d.len() == al.len(),
        ex_aligned(addr, d, al),
        0 <= c < amax && (addr - c) % amax == 0,
        0 <= k < amax && (addr + u + k) % amax == 0,
        0 <= u,
        a <= -c,
        u + k <= b,
        c + u + k <= n,
        n <= bsz,
        bsz % 16 == 0,
        base % 16 == 0,
        ex_ub(ops, a, b),
    ensures
        exists|s: int, g: int|
            {
                &&& gen_place(bsz, n, s, g, u)
                &&& ex_aligned(base + s + g, d, al)
                &&& -(s + g) <= 0 && u <= bsz - (s + g)
                &&& #[trigger] gen_ub(ops, bsz, s, g)
            },
{
    theorem_ex_placements(a, b, u, addr, c, k, amax, d, al, bsz, base, n);
    let sl = 0int;
    let gl = c;
    let sr = bsz - n;
    let gr = n - u - k;
    theorem_ex_side(ops, a, b, -(sl + gl), bsz - (sl + gl), -(sr + gr), bsz - (sr + gr));
    if ex_ub(ops, -(sl + gl), bsz - (sl + gl)) {
        assert(base + sl + gl == base + c);
        assert(gen_ub(ops, bsz, sl, gl));
        assert(gen_place(bsz, n, sl, gl, u) && ex_aligned(base + sl + gl, d, al) && -(sl + gl) <= 0
            && u <= bsz - (sl + gl));
    } else {
        assert(base + sr + gr == base + bsz - u - k);
        assert(gen_ub(ops, bsz, sr, gr));
        assert(gen_place(bsz, n, sr, gr, u) && ex_aligned(base + sr + gr, d, al) && -(sr + gr) <= 0
            && u <= bsz - (sr + gr));
    }
}

/// **One pointer: the separate call's allocation.** At a caller whose single pointer into an
/// allocation `a..b` has its pointee and the footprint's ranges through it at `0..u` inside that
/// allocation, the proof's separate call, whose allocation for that pointer is `0..u` itself
/// (it starts at the pointer and ends where the pointee or the last range ends), covers the
/// caller: a run that is undefined behavior in the caller's allocation is undefined behavior in
/// that one.
pub proof fn theorem_ex_tight(ops: Seq<ExOp>, a: int, b: int, u: int)
    requires
        a <= 0,
        u <= b,
        ex_ub(ops, a, b),
    ensures
        ex_ub(ops, 0, u),
{
    theorem_ex_side(ops, a, b, 0, u, 0, u);
}

/// **One pointer: the proof's own executions.** The executions of the proof in which the harness
/// gives the call its own pointers, by the call's values `v` (its non-pointer arguments, the
/// contents of its pointees, their lengths) and the pointer's allocation `a1..b1`, in positions
/// relative to the pointer (`own(v, a1, b1)`). Kani's check of the separate case: every one of them
/// is separate and tight (its allocation is `0..u(v)`, `u(v)` where the pointee or the footprint's
/// last range through the pointer ends). The hypothesis on the harness: one of them has the
/// caller's values `vc`. The function's run is a function of the values (`ops(v)`, in positions
/// relative to the pointer; Kani's memory predicates aside, `theorem_ex_queries`). Then, at a caller
/// with the values `vc` whose allocation `a..b` holds `0..u(vc)`, a proof that passes (no own
/// execution is undefined behavior) covers the caller.
pub proof fn theorem_ex_own<V>(ops: spec_fn(V) -> Seq<ExOp>, own: spec_fn(V, int, int) -> bool,
    u: spec_fn(V) -> int, vc: V, a: int, b: int)
    requires
        forall|v: V, a1: int, b1: int| #[trigger] own(v, a1, b1) ==> a1 == 0 && b1 == u(v),
        exists|a1: int, b1: int| #[trigger] own(vc, a1, b1),
        forall|v: V, a1: int, b1: int| #[trigger] own(v, a1, b1) ==> !ex_ub(ops(v), a1, b1),
        a <= 0,
        u(vc) <= b,
    ensures
        !ex_ub(ops(vc), a, b),
{
    let (a1, b1) = choose|a1: int, b1: int| #[trigger] own(vc, a1, b1);
    assert(a1 == 0 && b1 == u(vc));
    assert(!ex_ub(ops(vc), 0, u(vc)));
    if ex_ub(ops(vc), a, b) {
        theorem_ex_tight(ops(vc), a, b, u(vc));
    }
}

/// A query of Kani's memory predicates about the bytes `r..r + sz`.
pub open spec fn ex_query_in(r: int, sz: int, lo: int, hi: int) -> bool {
    lo <= r && r + sz <= hi
}

/// **Queries.** With the placements of `theorem_ex_placements` (the window of `n` bytes, the
/// start of what the pointers and ranges cover at `c` in it, or at `n - u - k`), a query about
/// bytes inside the widened span `-c..u + k` lies inside the caller's allocation and inside the
/// window at both placements, so it gets the same answer everywhere; any other query reaches
/// outside the window at one of the two placements, where the proof's record voids the proof.
/// For the separate call's allocation `0..u` (`theorem_ex_tight`), a query inside it is inside
/// the caller's allocation, and any other is outside that allocation, which voids the proof too.
pub proof fn theorem_ex_queries(r: int, sz: int, u: int, c: int, k: int, n: int, a: int, b: int)
    requires
        0 <= c,
        0 <= k,
        0 <= u,
        0 <= sz,
        c + u + k <= n,
        a <= -c,
        u + k <= b,
    ensures
        ex_query_in(r, sz, -c, u + k) ==> ex_query_in(r, sz, a, b) && ex_query_in(c + r, sz, 0, n)
            && ex_query_in((n - u - k) + r, sz, 0, n),
        !ex_query_in(r, sz, -c, u + k) ==> !ex_query_in(c + r, sz, 0, n) || !ex_query_in(
            (n - u - k) + r,
            sz,
            0,
            n,
        ),
        ex_query_in(r, sz, 0, u) ==> ex_query_in(r, sz, a, b),
{
}

// =============================================================================================
// Which of the call's pointers share an allocation
// =============================================================================================

/// A placement of the generated harness: the call's pointers in `b` point into its one buffer,
/// every other one into an allocation of its own (the harness's own pointers are each alone, and
/// so is every pointer of the separate call). It reproduces the caller's partition of the
/// pointers into allocations (`al[i]`: the allocation of pointer `i`) when two pointers share an
/// allocation exactly when they share one at the caller.
pub open spec fn ex_reproduces(al: Seq<nat>, b: ISet<nat>) -> bool {
    forall|i: int, j: int|
        0 <= i < al.len() && 0 <= j < al.len() ==> ((#[trigger] al[i] == #[trigger] al[j]) == (i
            == j || (b.contains(i as nat) && b.contains(j as nat))))
}

/// Pointers `i` and `j` are two of the call's pointers in one allocation.
pub open spec fn ex_pair(al: Seq<nat>, i: int, j: int) -> bool {
    0 <= i < al.len() && 0 <= j < al.len() && i != j && al[i] == al[j]
}

/// At most one allocation holds two or more of the call's pointers, and those are pointers the
/// generated harness makes (`raw`: the raw pointer arguments).
pub open spec fn ex_one_group(al: Seq<nat>, raw: ISet<nat>) -> bool {
    &&& forall|i: int, j: int, k: int, l: int|
        #[trigger] ex_pair(al, i, j) && #[trigger] ex_pair(al, k, l) ==> al[i] == al[k]
    &&& forall|i: int, j: int| #[trigger] ex_pair(al, i, j) ==> raw.contains(i as nat)
}

/// **Two allocations with two pointers each.** Some placement of the generated harness, with only
/// raw pointers in its buffer, reproduces the caller's partition of the call's pointers into
/// allocations exactly when at most one allocation holds two or more of them, all raw.
pub proof fn theorem_ex_partition(al: Seq<nat>, raw: ISet<nat>)
    ensures
        (exists|b: ISet<nat>| b.subset_of(raw) && #[trigger] ex_reproduces(al, b)) == ex_one_group(
            al,
            raw,
        ),
{
    if ex_one_group(al, raw) {
        if exists|i: int, j: int| #[trigger] ex_pair(al, i, j) {
            let (i0, j0) = choose|i: int, j: int| #[trigger] ex_pair(al, i, j);
            let b = ISet::new(|k: nat| k < al.len() && al[k as int] == al[i0]);
            assert(b.subset_of(raw)) by {
                assert forall|k: nat| b.contains(k) implies raw.contains(k) by {
                    if k as int != i0 {
                        assert(ex_pair(al, k as int, i0));
                    } else {
                        assert(ex_pair(al, i0, j0));
                    }
                }
            }
            assert(ex_reproduces(al, b)) by {
                assert forall|i: int, j: int| 0 <= i < al.len() && 0 <= j < al.len() implies ((
                #[trigger] al[i] == #[trigger] al[j]) == (i == j || (b.contains(i as nat)
                    && b.contains(j as nat)))) by {
                    if al[i] == al[j] && i != j {
                        assert(ex_pair(al, i, j));
                        assert(ex_pair(al, i0, j0));
                    }
                }
            }
        } else {
            let b = ISet::<nat>::empty();
            assert(ex_reproduces(al, b)) by {
                assert forall|i: int, j: int| 0 <= i < al.len() && 0 <= j < al.len() implies ((
                #[trigger] al[i] == #[trigger] al[j]) == (i == j || (b.contains(i as nat)
                    && b.contains(j as nat)))) by {
                    if al[i] == al[j] && i != j {
                        assert(ex_pair(al, i, j));
                    }
                }
            }
            assert(b.subset_of(raw));
        }
    }
    if exists|b: ISet<nat>| b.subset_of(raw) && #[trigger] ex_reproduces(al, b) {
        let b = choose|b: ISet<nat>| b.subset_of(raw) && #[trigger] ex_reproduces(al, b);
        assert forall|i: int, j: int, k: int, l: int|
            #[trigger] ex_pair(al, i, j) && #[trigger] ex_pair(al, k, l) implies al[i] == al[k] by {
            assert(al[i] == al[j]);
            assert(al[k] == al[l]);
            assert(b.contains(i as nat) && b.contains(k as nat));
        }
        assert forall|i: int, j: int| #[trigger] ex_pair(al, i, j) implies raw.contains(i as nat) by {
            assert(al[i] == al[j]);
            assert(b.contains(i as nat));
        }
    }
}

} // verus!
