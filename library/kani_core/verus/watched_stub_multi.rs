// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Several footprint stubs in one harness. The stub theorem replaces one call; a harness may
//! call several functions whose stubs it uses. Replaced in program order, each step is the
//! theorem with the stub's gate (`theorem_stub_sound_g`) at one call, whose prefix holds the
//! stubs before it and whose rest holds the bodies after it. So a failing run of the program with
//! every body gives a failing run of the harness with every stub (`theorem_stubs_sound`), and,
//! by `lemma_kani_witness`, one that fails as Kani reports. The mask code's form, with the stub
//! flag as Kani sets it, is `theorem_stubs_sound_mcode` (`watched_stub_mcode.rs`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::watched_stub::*;
use crate::watched_stub_own_call::{seg_g, call_stub_g};
use crate::watched_stub_after_call::theorem_stub_sound_g;

verus! {

/// A call of the harness and what comes before it: the statements since the previous call
/// (`pre`), the call (`k`), the called function's body (`body`), and whether the tracked byte is
/// in memory that the body allocates (`fresh`).
pub struct Seg {
    pub pre: Seq<Stmt>,
    pub k: Call,
    pub body: Seq<Stmt>,
    pub fresh: bool,
}

/// The call of `s` with its body, or with its stub and the stub's gate.
pub open spec fn callx(s: Seg, stub: bool) -> Seq<Stmt> {
    if stub {
        call_stub_g(s.k)
    } else {
        call_body(s.k, s.body)
    }
}

/// The harness with its first `j` calls stubbed and the others with their bodies, then `last`:
/// `prog(segs, last, 0)` is the program, `prog(segs, last, segs.len())` the harness Kani runs.
pub open spec fn prog(segs: Seq<Seg>, last: Seq<Stmt>, j: int) -> Seq<Stmt>
    decreases segs.len(),
{
    if segs.len() == 0 {
        last
    } else {
        segs[0].pre + (callx(segs[0], j > 0) + prog(segs.drop_first(), last, j - 1))
    }
}

/// What comes before call `j` when the calls before it are stubbed.
pub open spec fn prefix(segs: Seq<Seg>, j: int) -> Seq<Stmt>
    decreases segs.len(),
{
    if segs.len() == 0 {
        Seq::empty()
    } else if j <= 0 {
        segs[0].pre
    } else {
        segs[0].pre + (call_stub_g(segs[0].k) + prefix(segs.drop_first(), j - 1))
    }
}

/// What comes after call `j`: the calls after it with their bodies, then `last`.
pub open spec fn suffix(segs: Seq<Seg>, last: Seq<Stmt>, j: int) -> Seq<Stmt> {
    prog(segs.subrange(j + 1, segs.len() as int), last, 0)
}

/// The stub theorem's hypotheses at call `j`, in the program where the calls before it are
/// stubbed and the calls after it are not.
pub open spec fn call_ok_at(segs: Seq<Seg>, last: Seq<Stmt>, pv: ISet<nat>, j: int) -> bool {
    &&& call_wf(segs[j].k, segs[j].body, pv)
    &&& proof_ok(segs[j].k, segs[j].body, segs[j].fresh)
    &&& prot_closed(segs[j].body)
    &&& stmts_ok(suffix(segs, last, j), pv)
    &&& segs[j].fresh ==> no_retag(prefix(segs, j))
}

/// The hypotheses at every call, with one set of protector variables for the harness.
pub open spec fn stubs_ok(segs: Seq<Seg>, last: Seq<Stmt>, pv: ISet<nat>) -> bool {
    forall|j: int| 0 <= j < segs.len() ==> #[trigger] call_ok_at(segs, last, pv, j)
}

/// With no call stubbed, the count does not matter.
pub proof fn lemma_prog_none(segs: Seq<Seg>, last: Seq<Stmt>, j: int)
    requires j <= 0,
    ensures prog(segs, last, j) == prog(segs, last, 0),
    decreases segs.len(),
{
    if segs.len() > 0 {
        lemma_prog_none(segs.drop_first(), last, j - 1);
        lemma_prog_none(segs.drop_first(), last, -1);
    }
}

/// The program around call `j`: the prefix with the stubs before it, the call (with its body,
/// or with its stub and gate when the count includes it), and the rest with the bodies.
pub proof fn lemma_prog_split(segs: Seq<Seg>, last: Seq<Stmt>, j: int, stub: bool)
    requires 0 <= j < segs.len(),
    ensures
        prog(segs, last, if stub { j + 1 } else { j }) == prefix(segs, j) + (callx(segs[j], stub)
            + suffix(segs, last, j)),
    decreases j,
{
    let n = segs.len() as int;
    let d = segs.drop_first();
    assert(d =~= segs.subrange(1, n));
    if j == 0 {
        let s: int = if stub { 1 } else { 0 };
        lemma_prog_none(d, last, s - 1);
    } else {
        lemma_prog_split(d, last, j - 1, stub);
        assert(d[j - 1] == segs[j]);
        assert(d.subrange(j, n - 1) =~= segs.subrange(j + 1, n));
        let p0 = segs[0].pre;
        let g0 = call_stub_g(segs[0].k);
        let pd = prefix(d, j - 1);
        let r = callx(segs[j], stub) + suffix(segs, last, j);
        assert(p0 + (g0 + (pd + r)) =~= (p0 + (g0 + pd)) + r);
    }
}

/// From the program with the first `j` calls stubbed to the harness with every call stubbed:
/// each step is the stub theorem with the gate at one call.
pub proof fn lemma_stubs_chain(segs: Seq<Seg>, last: Seq<Stmt>, pv: ISet<nat>, j: int,
    chs: Seq<Ch>)
    requires
        stubs_ok(segs, last, pv),
        0 <= j <= segs.len(),
        chs.len() == prog(segs, last, j).len(),
        failed(run(init_cfg(), prog(segs, last, j), chs)),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == prog(segs, last, segs.len() as int).len() && failed(
            #[trigger] run(init_cfg(), prog(segs, last, segs.len() as int), chs2)),
    decreases segs.len() - j,
{
    if j < segs.len() {
        assert(call_ok_at(segs, last, pv, j));
        lemma_prog_split(segs, last, j, false);
        lemma_prog_split(segs, last, j, true);
        let s = segs[j];
        let pre = prefix(segs, j);
        let cont = suffix(segs, last, j);
        theorem_stub_sound_g(s.k, s.body, s.fresh, pv, pre, cont, chs);
        let chs2 = choose|chs2: Seq<Ch>| chs2.len() == pre.len() + call_stub_g(s.k).len() + cont.len()
            && failed(#[trigger] run(init_cfg(), pre + (call_stub_g(s.k) + cont), chs2));
        lemma_stubs_chain(segs, last, pv, j + 1, chs2);
    } else {
        assert(failed(run(init_cfg(), prog(segs, last, segs.len() as int), chs)));
    }
}

/// **Several footprint stubs in one harness.** If a run of the program with every call's body
/// fails (any slot), a run of the harness with every call replaced by its stub (with its gate)
/// fails as Kani reports it. The hypotheses: the stub theorem's at each call, in the program
/// where the calls before it are stubbed and the calls after it are not.
pub proof fn theorem_stubs_sound(segs: Seq<Seg>, last: Seq<Stmt>, pv: ISet<nat>, chs: Seq<Ch>)
    requires
        stubs_ok(segs, last, pv),
        chs.len() == prog(segs, last, 0).len(),
        failed(run(init_cfg(), prog(segs, last, 0), chs)),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == prog(segs, last, segs.len() as int).len() && kani_fails(
            #[trigger] run(init_cfg(), prog(segs, last, segs.len() as int), chs2)),
{
    lemma_stubs_chain(segs, last, pv, 0, chs);
    let pn = prog(segs, last, segs.len() as int);
    let chs1 = choose|chs2: Seq<Ch>| chs2.len() == pn.len() && failed(
        #[trigger] run(init_cfg(), pn, chs2));
    lemma_kani_witness(pn, chs1);
}

} // verus!
