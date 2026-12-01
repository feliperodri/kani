# Aliasing checks and contracts: findings and design (2026-11-03)

Question: can `-Z aliasing-checks` be combined with loop and function contracts so that the result
is sound, compositional reasoning? A colleague pointed out the core difficulty: the borrow state
(Stacked Borrows' stacks, Tree Borrows' tree) is ghost state of the program. An inductive proof
must havoc it at a loop head, and an invariant (or a contract) must say what survives.

## 1. What happens today (measured, `aliasing-core` + local fixes)

| Finding | Evidence |
|---|---|
| With aliasing checks on, **loop contracts were silently not applied**. The pass inserted code (`forget_all`, `drop_tag`) between the loop-contract register call and the jump that carries the contract, so CBMC saw a loop without a contract and unrolled it. Results were exact for bounded loops. A loop with a nondeterministic trip count never terminated. | `h.rs`: verifies at once without the flag, unrolls forever with it. The SSA shows `i == 0, 1, 2`. |
| `--dfcc` makes every static nondeterministic. The monitor's statics were excluded only for function-contract harnesses, so loop-contract harnesses started from an arbitrary monitor state. `aliasing_initialize` also called `kani::any`, which the checks instrument, so it ran monitor code on that state. | Trace: `ALIASING_STATE.count = 61` at `__CPROVER_initialize`. Fixed locally: `HarnessMetadata::checks_state` and `any_raw`. |
| With the contract attached, `goto-instrument` runs out of memory (more than 16 GB) on a trivial loop. To infer loop write sets, DFCC **inlines every call in the harness function**, which now includes the whole monitor. Explicit `loop_modifies` doesn't help: inference runs anyway. | `dfcc_infer_loop_assigns.cpp:342` (`goto_program_inline` on the function copy); OOM in "Instrumenting harness function". |
| Predicted (code reading; can't run until the out-of-memory issue is fixed): inferred targets are filtered to identifiers named in the harness function (`depends_on(expr, candidate_targets)`). So: **the monitor statics are never havocked**, and the step case starts from the borrow state at loop entry. **The ghost tag locals of pointers written in the loop are havocked to arbitrary values**, which can be valid tags of other references. Both are unsound. | `dfcc_infer_loop_assigns.cpp:237`. |
| `stub_verified`: calls replaced by contracts give inconclusive results, never false ones. | `c.rs`: `stub_ok`, `stub_ub_after`, `stub_ub_arg`. |

Function contracts being *checked* (`proof_for_contract`) work: the monitor starts fresh, and its
writes are allowed by the contract's assigns.

## 2. What a sound loop abstraction needs

At a loop head with a contract, the inductive step starts from an arbitrary iteration. For the
aliasing state that means:

1. **Tags that exist at loop entry** (count `n0`) keep their *ancestry*. Ancestors never change
   for an existing tag. Their *permissions* may have changed through accesses in earlier
   iterations.
2. **Tags created in earlier iterations** may still be alive, if a reference created in the loop
   is stored in a variable that outlives the iteration. Their ancestry is arbitrary, but they are
   descendants of tags that existed when they were created.
3. **Ghost tag locals** of pointer variables the loop assigns must not take arbitrary values. A
   havocked tag that happens to equal a valid tag is a false proof. Sound options: the unknown
   tag (inconclusive on use), or a fresh tag at least `n0` (point 2).
4. **Shadow tags** in memory the loop may write must be forgotten after the havoc (the generation
   bump at the head; done in the local fix).

## 3. The key property: Tree Borrows permissions only move one way

Every Tree Borrows transition moves a node's permission along a fixed partial order:

- `Reserved` goes to `Reserved(conflicted)`, `Active`, `Frozen` or `Disabled`;
- `Active` goes to `Frozen` or `Disabled`;
- `Frozen` goes to `Disabled`;
- `Disabled` is a sink;
- the `protected`, `conflicted` and `initialized` bits only get set during a protector's
  lifetime.

No access, reborrow, or deallocation ever moves a permission back up. (To be stated and proved as a
Verus lemma over our `local_step` / `foreign_step` specification: `step(n) ⊑ n` for every
transition.)

Consequence: there is an **inductive invariant over the borrow state that Kani can generate
itself**, with no user annotation:

> For every tag `t < n0`: `ancestors(t)` is unchanged, and `perm(t) ⊑ perm_entry(t)`.
> Every tag `t ≥ n0` is a descendant of some tag `< n0`.

It holds on entry, and it is preserved by any sequence of monitor operations, by the
monotonicity lemma, so it's inductive for any loop body. Kani implements it by havocking the
monitor at the loop head *within* that set: snapshot the entry state, then assume the relation.
This replaces "CBMC havocs whatever it infers" with a havoc whose soundness is proved once in Verus.

**Precision.** This alone loses everything the loop *doesn't* do. A reference `r` used only
locally in the loop would be havocked to "Active or worse", so `*r` after the loop spuriously
fails. Two ways to recover precision, both compatible with the above:

- **User predicates in loop invariants**: for example `kani::aliasing::can_write(r)` or
  `can_read(r)`, monotone facts about one tag ("permission at least X").
  - Like any invariant, they are asserted on entry and at the latch, and assumed after the havoc.
  - Because permissions are monotone, "at least X" is exactly the kind of fact that survives
    induction.
  - This is the "contracts explain the borrow state" part, but at the granularity of a
    reference, not of stacks or trees. Users name program references, never tags.
- **Automatic per-tag candidates** (Houdini-style): for each tag alive at entry, try "unchanged"
  as the invariant and keep it if the latch check passes. CBMC has no fixpoint over candidates,
  so this needs one extra run per candidate set, or a cheap syntactic pre-filter. Later.

## 4. Function contracts (`stub_verified`)

Tree Borrows already gives most of what a summary needs:

- **Protectors:** reference arguments are retagged and protected for the call. While protected,
  others can't disable them.
- **Return:** the callee's tags are dropped when it returns (`monitor_return`), except the
  returned ones.
- **Access range:** the callee's accesses to caller memory go through children of the argument
  tags (or through other pointers, see below).

A sound summary of a call replaced by its contract, on the caller's monitor:

- retag each reference argument (as today);
- perform a **read access** through each argument's tag over its referent, and a **write
  access** over each `modifies` target reached through it;
- give returned references a fresh child tag of the argument they may come from, or the unknown
  tag;
- havoc the shadow tags of the `modifies` targets.

Trusted assumption to state: the callee accesses caller memory only through its arguments, or
through pointers whose provenance it got from them. Its own `proof_for_contract` with aliasing
checks enforces the "no UB" side, but not the "no other pointers" side. Globals and exposed
pointers need a separate rule: make them unsupported in a stubbed call, at first.

## 5. Verus obligations (new)

1. Monotonicity: each `local_step` / `foreign_step` / reborrow / dealloc / return transition
   satisfies `perm' ⊑ perm`, with ancestors unchanged for existing tags.
2. The loop abstraction: the set `{s | rel(s_entry, s)}` is closed under all monitor operations
   (follows from 1). Hence assuming `rel` after a havoc is a sound over-approximation of the
   reachable states.
3. Stub summary: the summary access sequence over-approximates any callee behaviour that only
   accesses memory through children of the argument tags (refinement against the tree semantics).

## 6. Blockers and plan

1. **CBMC:** DFCC inlines every call in the harness to infer loop write sets. Options:
   - a CBMC change: skip inference when all loops have explicit assigns, or don't inline
     `__VERIFIER_*` and `__CPROVER_*` functions;
   - a Kani change: make the monitor calls cheap to inline.

   Needed before anything runs.
2. **Kani:** loop-head abstraction of the monitor (section 3); tag locals written in the loop set
   to the unknown tag after the havoc (section 2.3); generation bump after the havoc (done).
3. **Verus:** obligations 1 and 2.
4. **API:** `can_read` / `can_write` predicates for invariants; tests against Miri on unrolled
   versions of the same loops.
5. **Function contract summaries** (section 4), after loops.

Until 1 and 2 land, aliasing checks with loop contracts must be reported as unsupported rather than
silently unrolled. The local fix makes them out of memory instead, which is honest but not useful.

## Local changes (uncommitted)

- `HarnessMetadata::checks_state` and driver `--nondet-static-exclude` for loop-contract harnesses.
- `aliasing_initialize` uses `any_raw` (a hook) instead of `any`.
- The aliasing pass inserts nothing after the loop-contract register call, and forgets shadow tags
  at the loop head instead.

Test files: `c.rs`, `d.rs`, `e.rs`, `f.rs`, `g.rs`, `h.rs`, `h_mod.rs` in this directory.
