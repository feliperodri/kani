// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! A footprint function's body that reaches the tracked byte through its allocation's root fails
//! its proof, where the byte is not memory the body allocated. The name of a static gives a
//! pointer with the root tag (`Stmt::Root`), and an access or a retag that reads through it is a
//! foreign access to every tag below the root. The proof's havoc (`havoc_ok`) admits a caller
//! state in which `W` holds a protected Active node that every argument of the call points below:
//! the body's accesses through its arguments are local to it, and the first access through the
//! root is undefined behavior that `W` rejects (`theorem_root_access_fails`). So, in the global
//! case of what the body can observe, a body whose proof passes reaches a static that is the
//! tracked allocation only through the call's pointers, which the check of globals rejects, or
//! through a `static` footprint item, which keeps its gate.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_stub::*;

verus! {

/// The caller's tag in `W`: protected, Active, so initialized; weak, so the footprint's
/// deallocations do not fail on it.
pub open spec fn root_node() -> WNode {
    WNode { perm: Perm::Active, protected: true, strong: false, initialized: true, cell: false }
}

pub open spec fn root_mon() -> SMon {
    SMon { w: Some(root_node()), t: None, tw: false, wt: false }
}

/// A pointer below `W`.
pub open spec fn root_below() -> SPtr {
    SPtr::Tag { w: true, t: false, own: Own::No }
}

/// Every pointer variable points below `W` or is unknown.
pub open spec fn root_env(env: Map<nat, SPtr>) -> bool {
    forall|v: nat| #[trigger] env.dom().contains(v) ==> (env[v] == root_below() || env[v] is Unknown)
}

/// The caller's variables, each with a pointer below `W`.
pub open spec fn root_args(cv: Seq<nat>) -> Map<nat, SPtr>
    decreases cv.len(),
{
    if cv.len() == 0 {
        Map::empty()
    } else {
        root_args(cv.drop_last()).insert(cv.last(), root_below())
    }
}

proof fn lemma_root_args(cv: Seq<nat>)
    ensures
        root_env(root_args(cv)),
        forall|i: int|
            0 <= i < cv.len() ==> root_args(cv).dom().contains(#[trigger] cv[i]) && root_args(cv)[cv[i]]
                == root_below(),
    decreases cv.len(),
{
    if cv.len() > 0 {
        lemma_root_args(cv.drop_last());
        assert forall|i: int| 0 <= i < cv.len() implies root_args(cv).dom().contains(#[trigger] cv[i])
            && root_args(cv)[cv[i]] == root_below() by {
            if i < cv.len() - 1 {
                assert(cv.drop_last()[i] == cv[i]);
            }
        }
    }
}

/// An access local to `W` leaves it as it is; a foreign one is undefined behavior.
proof fn lemma_root_node(wr: bool)
    ensures
        kstep(root_node(), K::L, wr) == Some(root_node()),
        kstep(root_node(), K::F, wr) is None,
{
    assert(of_node(Node { initialized: true, ..as_node(root_node()) }) == root_node());
}

/// A statement other than `Root`, with no choice, keeps the configuration: the monitor as it is,
/// every pointer below `W` or unknown; or it is undecided.
proof fn lemma_root_step(c: Cfg, st: Stmt)
    requires
        c.m == root_mon(),
        root_env(c.env),
        !(st is Root),
    ensures
        ({
            let o = sstep(c, st, Ch::No);
            o is Unsup || (o is Ok && o->Ok_0.m == root_mon() && root_env(o->Ok_0.env))
        }),
{
    lemma_root_node(false);
    lemma_root_node(true);
    match st {
        Stmt::Acc { v, wr } => {},
        Stmt::Retag { dst, src, g } => {},
        Stmt::End { v } => {},
        Stmt::Dealloc { v } => {},
        Stmt::Copy { dst, src } => {},
        Stmt::Pass { dst, src } => {},
        Stmt::Forget { dst } => {},
        Stmt::Keep { dst, src, node } => {},
        _ => {},
    }
}

proof fn lemma_root_run(c: Cfg, ss: Seq<Stmt>)
    requires
        c.m == root_mon(),
        root_env(c.env),
        forall|n: int| 0 <= n < ss.len() ==> !(#[trigger] ss[n] is Root),
    ensures
        ({
            let o = run(c, ss, nos(ss.len()));
            o is Unsup || (o is Ok && o->Ok_0.m == root_mon() && root_env(o->Ok_0.env))
        }),
    decreases ss.len(),
{
    if ss.len() > 0 {
        assert(!(ss[0] is Root));
        lemma_root_step(c, ss[0]);
        let chs = nos(ss.len());
        assert(chs[0] == Ch::No);
        assert(chs.drop_first() =~= nos((ss.len() - 1) as nat));
        match sstep(c, ss[0], Ch::No) {
            SOut::Ok(c2) => {
                assert forall|n: int| 0 <= n < ss.drop_first().len() implies !(
                #[trigger] ss.drop_first()[n] is Root) by {
                    assert(ss.drop_first()[n] == ss[n + 1]);
                }
                lemma_root_run(c2, ss.drop_first());
            },
            _ => {},
        }
    }
}

/// The body's first statement through the root: an access, or a retag that reads.
pub open spec fn root_use(st: Stmt, d: nat) -> bool {
    ||| st matches Stmt::Acc { v, .. } && v == d
    ||| st matches Stmt::Retag { src, g, .. } && src == d && g.covers && !new_is_cell(g)
}

/// **A root access fails the proof.** A body that, before it makes any pointer with the root tag,
/// runs any statements, then makes one (`Root`, a static's name) and reads or writes the tracked
/// byte through it, or retags it with a read, fails its proof where the byte is not memory the
/// body allocated: in the instance where `W` holds a protected Active node below which every
/// argument points, nothing before the root's use is undefined behavior (accesses through the
/// arguments are local to `W`), and the use is a foreign access that `W` rejects.
pub proof fn theorem_root_access_fails(k: Call, pre: Seq<Stmt>, d: nat, st: Stmt, rest: Seq<Stmt>)
    requires
        forall|n: int| 0 <= n < pre.len() ==> !(#[trigger] pre[n] is Root),
        root_use(st, d),
    ensures
        !proof_ok(k, pre + (seq![Stmt::Root { dst: d }, st] + rest), false),
{
    let body = pre + (seq![Stmt::Root { dst: d }, st] + rest);
    lemma_root_args(k.cv);
    let c0 = Cfg { m: root_mon(), env: root_args(k.cv) };
    let che = nos(k.cv.len());
    let chb = nos(body.len());
    // The instance is one the havoc admits.
    assert(sn_ok(root_node()));
    assert(env_ok(c0.m, c0.env)) by {
        assert forall|v: nat| c0.env.dom().contains(v) implies ptr_ok(c0.m, #[trigger] c0.env[v]) by {
            assert(c0.env[v] == root_below() || c0.env[v] is Unknown);
        }
    }
    assert forall|i: int| 0 <= i < k.cv.len() implies (#[trigger] k.entry[i] is Out || plain_tag(
        get(c0.env, k.cv[i]),
    )) by {
        assert(c0.env.dom().contains(k.cv[i]));
    }
    assert(havoc_ok(k, c0, false));
    // The entry and the footprint's replay: no undefined behavior.
    let se = seg_e(k);
    assert forall|n: int| 0 <= n < se.len() implies !(#[trigger] se[n] is Root) by {
        assert(se[n] == entry_stmt(k, n));
    }
    lemma_root_run(c0, se);
    assert(se.len() == k.cv.len());
    if let SOut::Ok(c1) = run(c0, se, che) {
        let sa = seg_a(k);
        assert forall|n: int| 0 <= n < sa.len() implies !(#[trigger] sa[n] is Root) by {}
        lemma_root_run(c1, sa);
        assert(sa.len() == k.fp.len());
        if let SOut::Ok(cs1) = run(c1, sa, nos(k.fp.len())) {
            // The body: what comes before the root's use keeps the instance, then the use fails.
            let pb = pbody(body, false);
            let p1 = pbody(pre, false);
            let p2 = seq![Stmt::Root { dst: d }, st] + pbody(rest, false);
            assert(pb =~= p1 + p2) by {
                assert forall|n: int| 0 <= n < pb.len() implies #[trigger] pb[n] == (p1 + p2)[n] by {
                    if n < pre.len() {
                        assert(body[n] == pre[n]);
                    } else if n == pre.len() {
                        assert(body[n] == Stmt::Root { dst: d });
                    } else if n == pre.len() + 1 {
                        assert(body[n] == st);
                    } else {
                        assert(body[n] == rest[n - pre.len() - 2]);
                    }
                }
            }
            assert forall|n: int| 0 <= n < p1.len() implies !(#[trigger] p1[n] is Root) by {
                assert(!(pre[n] is Root));
            }
            let ch1 = nos(p1.len());
            let ch2 = nos(p2.len());
            assert(chb =~= ch1 + ch2);
            lemma_run_append(c1, p1, p2, ch1, ch2);
            lemma_root_run(c1, p1);
            if let SOut::Ok(c2) = run(c1, p1, ch1) {
                lemma_root_node(false);
                lemma_root_node(true);
                let c3 = set(c2, d, SPtr::Tag { w: false, t: false, own: Own::No });
                assert(p2[0] == Stmt::Root { dst: d });
                assert(ch2[0] == Ch::No);
                assert(sstep(c2, p2[0], ch2[0]) == SOut::Ok(c3));
                assert(p2.drop_first()[0] == st);
                assert(ch2.drop_first()[0] == Ch::No);
                assert(get(c3.env, d) == SPtr::Tag { w: false, t: false, own: Own::No });
                assert(sstep(c3, st, Ch::No) == SOut::Ub(true));
                assert(run(c3, p2.drop_first(), ch2.drop_first()) == SOut::Ub(true));
                assert(run(c2, p2, ch2) == SOut::Ub(true));
            }
            assert(!proof_inst_ok(k, body, false, c0, che, chb));
        } else {
            assert(!proof_inst_ok(k, body, false, c0, che, chb));
        }
    } else {
        assert(!proof_inst_ok(k, body, false, c0, che, chb));
    }
}

} // verus!
