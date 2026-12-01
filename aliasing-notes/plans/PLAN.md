# Aliasing models for Rust: Stacked Borrows, Tree Borrows, and an incremental Kani implementation plan

Source: Felipe's plan, given 2026-10-23. Kept verbatim in substance; this file is the authoritative
plan. Progress against it is tracked in [STATUS.md](STATUS.md).

## Purpose

This note is meant to be directly usable by a coding/research agent. The objective is to
incrementally add a Rust aliasing model to Kani, starting from rules shared by Stacked Borrows and
Tree Borrows, validating every rule against Miri, proving the aliasing monitor/refinement
obligations with Verus, and preserving regression/performance evidence at every step.

## Core references

Stacked Borrows: Ralf Jung, Hoang-Hai Dang, Jeehoon Kang, Derek Dreyer. "Stacked Borrows: An
Aliasing Model for Rust." POPL 2020 / PACMPL. DOI: 10.1145/3371109.
- https://plv.mpi-sws.org/rustbelt/stacked-borrows/paper.pdf
- https://www.ralfj.de/blog/2019/11/18/stacked-borrows-paper.html
- https://www.ralfj.de/blog/2018/08/07/stacked-borrows.html

Tree Borrows: Neven Villani, Johannes Hostert, Derek Dreyer, Ralf Jung. "Tree Borrows." PLDI 2025,
Proc. ACM Program. Lang. 9, Article 188. DOI: 10.1145/3735592.
- https://research.ralfj.de/papers/2025-pldi-tree-borrows.pdf
- https://plf.inf.ethz.ch/research/pldi25-tree-borrows.html
- https://www.ralfj.de/blog/2025/07/07/tree-borrows-paper.html

## Important scope note

Tree Borrows is an actively implemented/researched candidate aliasing model, not a final
normative Rust specification. Say "conformance to the implemented subset/current Tree Borrows
model", not "all Rust aliasing UB is eliminated".

## Architectural model in Kani

Keep the existing CBMC/Kani memory identity model as the base: pointer location =
(object_id, offset). Add aliasing authority separately: tracked pointer/reference =
(object_id, offset, borrow_tag). Maintain aliasing metadata associated with the CBMC memory object
identity, conceptually `object_id -> { borrow_tag -> metadata }`. Metadata evolves by stage
(parent/ancestry, permission state, protected status, affected byte/range, later
Tree-Borrows-specific state).

- object_id + offset answers "which memory?"; borrow_tag answers "with what aliasing authority?"
- Do not replace the CBMC memory model. Add a second semantic layer over it.

## How aliasing becomes a Kani proof obligation

Do not rely on one final assertion at program exit. Instrument each relevant event (read, write,
reborrow/reference creation, deallocation; later protector/lifetime transitions and
provenance-sensitive operations). Each event updates symbolic aliasing state and creates a local
property obligation, conceptually
`assert(alias_access_is_valid(tag, object_id, offset_or_range, access_kind, alias_state))`.
The CBMC/Kani proof asks whether any symbolic execution covered by the harness can make one of
these local assertions fail. A final global consistency assertion may exist, but is secondary.

## Validation philosophy

Every rule/stage needs three independent forms of evidence:
- **A. Kani implementation**: the rule in the monitor/state machine and compiler instrumentation.
- **B. Verus refinement proof**: a mathematical/specification-level model of the rule, and a proof
  that the concrete transition implemented by the Kani aliasing monitor refines/respects it. The
  target is the aliasing monitor/state machine, not the whole Kani compiler.
- **C. Differential conformance testing against Miri**: reuse/minimize Miri Tree Borrows
  regression/litmus tests for the rule; compare Miri's acceptance/UB with Kani's result; positive
  and negative examples both required.

Chain of confidence: reference semantics/paper -> Verus proof of monitor transitions -> Miri
differential tests validating operational behavior/instrumentation.

## Rule implementation loop (mandatory for every stage)

1. Identify the precise rule in the Stacked/Tree Borrows sources.
2. State it independently as a small formal specification.
3. Implement only that rule (and unavoidable supporting infrastructure) in Kani.
4. Add/extend the Verus model and prove refinement/correctness of the transition.
5. Mine/create Miri examples for the rule.
6. Run Kani vs Miri differential conformance tests.
7. Add all examples and discrepancies as permanent regression tests.
8. Re-run every earlier stage's regression/proof suite.
9. Measure symbolic-state/formula/solver cost.
10. Document the exact guarantee obtained and the still-missing rules.
11. Only then proceed to the next rule.

### Definition of done for a rule

Kani implementation compiles/integrates; Verus proof passes; Kani and Miri agree on the intended
conformance suite for the rule; all older regressions/proofs still pass; cost/performance impact
measured; known differences from full Tree Borrows documented.

## Cascading dependency principle

The order is a dependency order. The agent may reorder if repository investigation reveals a
cleaner dependency structure, but must explain the dependency, keep "smallest useful semantic
increment first", keep common SB/TB infrastructure before TB-specific semantics where possible,
and keep all per-stage proof/testing gates. One authoritative implementation of the current
rule/state machine at a time; parallelize only research/test mining/benchmarking.

## Roadmap

- **Stage 0 — Tags and instrumentation only.** Fresh tag per tracked borrow/reborrow; propagate tag
  metadata; record parent/source tag; instrument reads/writes/reborrow/deallocation; no rejection.
  Guarantee: traceability only.
- **Stage 1 — Parent/reborrow relation.** Maintain ancestry; same/descendant/unrelated queries.
- **Stage 2 — Minimal Valid/Invalid invalidation.** Coarse Valid/Invalid; a small documented set of
  conflicting writes invalidates competing authority; access through Invalid is a violation.
- **Stage 3 — Coarse shared-vs-mutable permissions.**
- **Stage 4 — Local/descendant vs foreign/other-branch accesses.**
- **Stage 5 — Range/byte-aware aliasing state.**
- **Stage 6 — Tree-Borrows-specific permission state machine** (exact local/foreign transitions,
  disabled states, for a chosen reference version).
- **Stage 7 — Reserved/activation behavior for mutable borrows.**
- **Stage 8 — Freezing and UnsafeCell.**
- **Stage 9 — Function protectors / call boundaries** (strong/weak only if required).
- **Stage 10 — Deallocation/lifetime integration.**
- **Stage 11 — Provenance/exposure/raw-pointer edge cases** (exposed provenance, int/ptr
  conversions, raw pointer copying/reconstruction). Claim only the subset implemented and verified.
- **Stage 12 — Advanced cases.** ZSTs, Pin, packed/misaligned fields, enum/layout edge cases,
  uninitialized memory interactions, concurrency if ever in scope.

### Common vs model-specific

Common/portable early layer: tags, ancestry, checks on reads/writes, coarse read-vs-write
authority, invalidation of clearly conflicting authority, rejection through invalidated
authority, eventual call/lifetime protection.

TB-specific later layer: tree-shaped sibling/ancestor semantics as authoritative, exact permission
state machine, reserved/activation, exact local/foreign transitions, exact protectors, byte-level
freezing/UnsafeCell.

Avoid baking in SB specifics: a literal stack, popping as the invalidation mechanism, SB item kinds.

## Differential conformance testing against Miri

For every stage: find relevant Miri regression/litmus tests; reduce to minimal Rust cases; classify
as Miri-accept or Miri-UB under Tree Borrows; adapt to Kani harnesses preserving semantics; run Kani
for chosen monomorphized types; compare.

Buckets: Miri rejects/Kani accepts (missing rule or under-checking); Miri accepts/Kani rejects (too
strict, wrong instrumentation, or intentionally conservative, documented); both agree.

Agreement with Miri's suite is a differential-conformance proxy, not a proof of equivalence.

Milestone wording: "Kani symbolically checks a documented subset of Tree-Borrows-style aliasing
rules, has Verus proofs for the aliasing monitor transitions in that subset, and agrees with Miri on
a curated conformance suite for the same subset."

## Verus proof plan

Do not prove the whole Kani compiler. Isolate the aliasing monitor/state machine (create_tag /
reborrow, read_transition, write_transition, invalidate, deallocate_transition, later protector and
provenance transitions). Per stage: a spec relation/transition in Verus and proofs such as
"if kani_alias_step(state, event) accepts and returns state', then SpecStep(stage_spec, state,
event, state') holds", plus invariants (parent relation well-formed, no use of invalid tags
accepted, permission invariants preserved, no silent re-enabling of authority). The compiler
instrumentation boundary is validated by regression tests and Miri differential testing.

## Symbolic-execution cost measurements (every stage)

Verification time; solver time; formula size / CBMC statistics; number of alias-state
updates/checks; memory overhead; effect on representative Kani harnesses; whether function
contracts reduce cost. Research value: precision gained per rule vs symbolic-state/solver cost.

## Function and loop contracts (future)

Contracts summarizing aliasing effects (regions borrowed, authority consumed/returned, aliases
remaining valid, regions preserved); loop contracts with stable aliasing invariants. Not required
for the first stages.

## Agent organization

Orchestrator (owns the DAG and current stage, does not advance while gates fail);
Reference/Miri subagent (rule -> paper/Miri mapping, litmus corpus); Kani instrumentation subagent
(implements the fixed stage spec); Verus subagent (stage spec and refinement proofs);
Regression/conformance subagent (ports Miri cases, comparison matrix); Performance subagent;
Scientific-writing / LaTeX subagent.

### LaTeX report (maintained continuously from Stage 0)

English LaTeX research report, synchronized with implementation, Verus proofs, Miri results and
measured guarantees. Introduction (Kani lacks an aliasing model; incremental transcription of a
documented TB subset); background on SB and TB separating common from TB-specific rules;
mathematical formalization per stage (states, tags, ancestry, permissions, events, transitions).
Per stage: source rule; mathematical rule; Kani representation and instrumentation; the symbolic
proof obligation; the Verus theorem/invariants and scope; Miri corpus and outcomes; regression
tests; cost; cumulative guarantee; limitations. Sections: cumulative conservative "Guarantees";
"Validation methodology" (paper -> Verus -> Miri, plus regression/perf); trusted assumptions/TCB
(chosen TB reference, unverified instrumentation, Verus/solver, TB experimental status);
reproducibility appendix (commands, versions/commits, test names, benchmark config, artifact
paths). Update after every stage gate. Figures/tables: dependency diagram, memory + tag
architecture, per-stage guarantee table, Kani-vs-Miri matrix, Verus theorem inventory,
performance table/plot. Never invent results; mark pending items as pending/TODO.

Suggested structure: 1 Introduction; 2 Background and Motivation (2.1 Kani and CBMC memory model,
2.2 SB, 2.3 TB); 3 Design Goals and Incremental Methodology; 4 Aliasing State Representation in
Kani; 5 Cascading Rule Formalization and Implementation (one subsection per stage); 6 Formal
Validation with Verus; 7 Differential Conformance Testing with Miri; 8 Regression and Performance
Evaluation; 9 Guarantees and Trusted Assumptions; 10 Limitations and Threats to Validity;
11 Related Work; 12 Conclusion; Appendix A Reproducibility; Appendix B Rule/Proof/Test Matrix.

## First concrete milestone (MVP)

Fresh tags; parent relation; local symbolic aliasing metadata indexed from CBMC object identity;
local checks on memory events; minimal Valid/Invalid semantics for one well-defined class of
conflicting access; Verus proof for that transition/invariant; small Miri/Kani conformance suite
with valid and invalid examples; permanent regressions; performance baseline; LaTeX sections with
the exact semantics, proof statement, conformance evidence, measured cost and conservative
guarantee. Do not begin with byte ranges, UnsafeCell, protectors, provenance, or the full TB state
machine.

## Additional instructions (2026-10-23)

- Soundness is the priority: inconclusive (unknown provenance) results are fine and wanted; they
  mark what to tackle later. Never let an unchecked access pass silently.
- Be rigorous locally before sending any PR.
- Shadow tags for pointers stored in memory: noted, implement only after a full performance
  analysis of the current state and after answering the open questions.
- Performance runs must have time and memory limits so nothing hangs.
