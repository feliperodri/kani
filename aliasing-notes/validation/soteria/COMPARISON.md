# Checking Tree Borrows: Kani `-Z aliasing-checks`, Soteria Rust, and Mineral

Date: 2026-11-04. Read-only study; nothing was built or run except text extraction of the paper
and tallies of existing local result files.

Sources and the exact revisions read:

- **Kani**: `/local/home/felisous/kani-alias`, branch `aliasing-contracts`, commit `771c23210`
  (2026-11-04). RFC 0016 at `/local/home/felisous/kani-rfc/rfc/src/rfcs/0016-aliasing-checks.md`.
  Paths below are relative to the repository root. `aliasing.rs` is
  `library/kani_core/src/aliasing.rs`, `monitor.rs` is `library/kani_core/src/aliasing_monitor.rs`,
  `verus.rs` is `library/kani_core/verus/aliasing_monitor.rs`, `check_aliasing.rs` is
  `kani-compiler/src/kani_middle/transform/check_aliasing.rs`.
- **Soteria**: paper "Soteria: Efficient Symbolic Execution as a Functional Library" (Ayoun,
  Sjöstedt, Raad), PACMPL, published 2026-06-08, DOI 10.1145/3808306. The ACM page returned 403,
  so I read arXiv 2511.08729v6 (HTML version), which acknowledges the PLDI 2026 reviewers.
  Section numbers below are the paper's. Source: `github.com/soteria-tools/soteria` no longer
  exists (the organisation has only a `.github` repository whose profile reads "We are embarking on
  a new adventure"). I read the public copy `github.com/filipeom/soteria`, commit `1a4839df`
  (2026-09-18), whose history has commits by the paper's authors. It is at
  `/tmp/soteria-src/repo`; paths below are relative to `soteria-rust/lib/` unless they start with
  `soteria/` or `soteria-rust/`.
- **Mineral**: `/local/home/felisous/exp/alias/related/mineral/` (shallow clone of commit
  `b4a50251`), and the earlier report `mineral-tree-borrows.md` next to this file, which I had
  re-checked claim by claim against the source (section "Mineral: re-check of the earlier report").

## Summary

The three tools are different kinds of tool, and that decides most of the comparison. Soteria
Rust is a whole-program symbolic executor: it explores one path at a time, and on each path the
Tree Borrows state is an ordinary concrete data structure (a tree of integer tags per allocation,
and a per-byte-range permission map), so it can follow Miri's rules on every byte without the
encoding tricks Kani needs. Kani compiles the monitor into the program that CBMC model-checks, so
it tracks one nondeterministically chosen byte with at most 64 tags in bit masks, and pays for
symbolic tag counts where paths merge. Mineral is a Lean interpreter whose Tree Borrows layer runs
on concrete trees and is not used by any of its verification machinery. Only Kani can verify a
loop with a symbolic trip count, or a recursive function, free of aliasing violations for all
iterations: Soteria Rust has no loop invariants or function summaries (it ignores `requires`,
`ensures` and `proof_for_contract`), and Mineral's loop and contract rules all run on its memory
instance without Tree Borrows. In exchange, Soteria checks every byte, keeps tags inside pointer
values stored anywhere in memory, has no tag limit, and is reported to be faster on heap-heavy
code. Soteria also silently skips the aliasing check for pointers created from integers and for
nondeterministic pointers, treats deallocation as a read, and has no implicit access at the end
of a protector; Kani checks all three, and reports what it cannot follow as inconclusive.

| | Kani `-Z aliasing-checks` | Soteria Rust | Mineral (TBRange) |
|---|---|---|---|
| Technique | Bounded model checking (CBMC); monitor compiled into the program | Forward symbolic execution, one path at a time, Z3 | Lean interpreter, concrete trees |
| Location granularity | One byte per execution, chosen nondeterministically | Every byte, per-range leaves of a symbolic byte tree | One range per tag node; no splitting |
| Tags | `u8` values in CBMC, symbolic where paths merge; at most 64 live | Concrete OCaml integers per path; unbounded; garbage collected | Concrete `Nat` |
| Tags of pointers in memory | CBMC shadow memory, invalidated by a generation counter | Field of the pointer value itself | Provenance fragment on each stored byte |
| Reserved / conflicted | Yes | Yes | Conflicted only when protected |
| Protectors strong / weak | Both (Box weak) | Both (Box weak) | Strong only; Box argument refused |
| Implicit access at protector end | Yes | No | No |
| Interior mutability | Per byte (first 64 bytes of the pointee) | Per type: whole pointee is `Cell`/`ReservedIM` if the type contains an `UnsafeCell` | No |
| Wildcard / exposed provenance | Miri's wildcard rules | Not checked: pointers from integers carry no tag and skip the check | Not represented; untracked access passes |
| Deallocation | Write access, then strong-protector check | Read access, then "any strong protector in the tree" check | Write access |
| Unbounded loops | Loop contracts with an automatic monotone borrow invariant | No; fuel, then dropped paths with a warning | No (loop rules run without Tree Borrows) |
| Recursion / function contracts | `proof_for_contract` and `stub_verified` with borrow-state summaries | No; contract attributes ignored | No |
| When it cannot track | Fails with a distinct inconclusive message | Gives up ("unknown" outcome) for unsupported features; silently passes untagged pointers | Named refusal for some cases, silent `.ok` for others |
| Mechanized proof | Verus: monitor code refines a transcription of Miri's rules | Monad soundness on paper (Theorem 6.1); no proof about Rust or Tree Borrows | Lean kernel; TB only concrete `decide` tests, no general TB lemma |
| Miri borrow tests | 165 files: 77 both UB, 57 both pass, 0 disagree, 19 inconclusive | Whole Miri suite (509 tests, 420 pass); no Tree Borrows breakdown | 314 corpus cases under TBRange, graded against Stacked Borrows Miri; TB UB cases hand-labelled |

## 1. Semantics coverage

### Kani

The monitor's access transition is one function, `monitor_apply` (`monitor.rs` L196-259). Its
rules, read from the code:

- A local access through a disabled tag is UB (L223-225).
- A local write through a frozen tag is UB (L231-233).
- A local write through a protected, conflicted Reserved is UB (L235-237).
- A foreign write disables every valid foreign tag except an interior-mutable Reserved that was
  never written (L239), and is UB if it disables a protected tag that is initialized at the
  byte (L240-242).
- A foreign read is UB on a protected Active (L248-250), makes a protected Reserved conflicted
  (L251), and freezes an unprotected Active (L252).
- A local access marks every local tag initialized (L254), which is Miri's per-location
  "accessed" bit, set for the accessed tag and all its ancestors.

Other features in the current code:

- **Protectors, strong and weak.** The instrumentation retags `Box` contents like `&mut` with
  `is_box` (`check_aliasing.rs` L189-195, L910-919) and passes `is_strong` to the monitor
  (L1165, L1181, L2383-2406). The monitor keeps a `strong` mask (`monitor.rs` L97).
- **Implicit access at protector end.** On `Return`, each protector tag gets `EndProtector`
  (`check_aliasing.rs` L2068-2077), and `monitor_end_protector` (`monitor.rs` L1508-1549)
  performs Miri's `perform_protector_end_access`: a write if the tag is Active, otherwise a read,
  that its descendants do not see, skipping wildcard trees that may hang below the tag.
- **Deallocation.** `monitor_dealloc` (`monitor.rs` L1418-1432) is a write access through the
  deallocating tag, then UB if a strongly protected, initialized, non-`Cell` tag exists
  (Miri's `ProtectedDealloc`). The instrumentation inserts it at deallocation
  (`check_aliasing.rs` L2177-2205).
- **Interior mutability**, per byte: `in_cell` tests a 64-bit mask of `UnsafeCell` bytes of the
  pointee (`aliasing.rs` L527-538). A shared reference to cell bytes acts through its parent's tag
  (`monitor_eff`, `monitor.rs` L183-188), which is how the monitor models Miri's `Cell`
  permission. Enums or unions containing an `UnsafeCell`, cells past the first 64 bytes, and
  unsized types containing one get the unknown tag (user docs, "What a successful verification
  means").
- **Wildcard / exposed provenance.** `monitor_expose` (L1461-1468) records exposed tags; pointers
  from integers get `EXPOSED_TAG` and start wildcard trees; `monitor_wildcard_access` (L1285)
  implements Miri's `perform_wildcard_access`. Once a pointer with an unknown tag was exposed,
  wildcard accesses are inconclusive (`unknown_exposed`, `ACCESS_UNKNOWN_EXPOSED`).
- **Zero-sized accesses**: `monitor_covers` (`monitor.rs` L170-174) is false for `size == 0`, so
  a zero-sized access never reaches the monitor.
- **Ranges.** Only the tracked byte has state. Whether an access or a retag covers it is
  `monitor_covers`. Retags read the pointee range through the parent, as in Miri.

Stale documentation: RFC 0016 "Out of scope" (L303-304) and the user documentation
(`docs/src/reference/experimental/aliasing-checks.md`, "Rules that are not checked" and "Status")
still list weak protectors, the protector-end access and deallocation as a write as future work.
The code above, present since commit `4e3f1872d` (2026-10-24), implements all three, and the
Verus README lists theorems for them (`monitor_dealloc`, `monitor_end_protector`). The user
documentation also still says pointers read back from memory always get the unknown tag and that
tags pass for at most four arguments, while the code has shadow tags (`aliasing.rs` L402-445) and
`MAX_ARG_TAGS = 8` (L32). I did not run the tests that would show these features end to end.

Known gaps (RFC and docs): no tags through function pointers; `&dyn` receiver calls are listed as
inconclusive in the RFC, although `aliasing_arg_tag` and `aliasing_ret_tag` now also match a trait
method id (`aliasing.rs` L706-718, L824-838), so this may be partly addressed; multi-element
copies of pointer-holding values lose shadow tags; transmutes through bytes and threads are
unsupported. Two-phase borrows: the local Kani-vs-Miri litmus results list `ok_two_phase` as
`UNKNOWN` (`/local/home/felisous/exp/alias/results-v14.txt`).

### Soteria Rust

The transition table is `transition` in `tree_borrows/raw.ml` L44-74. States are
`Reserved of bool | Unique | Frozen | ReservedIM | Cell | Disabled` (`tree_borrows/tree_borrows_intf.ml`
L71), with protectors `Strong | Weak` (L72).

- **Unprotected** (L45-61): Reserved stays on reads; local write gives Unique (Active), foreign
  write gives Disabled; Unique becomes Frozen on a foreign read and Disabled on a foreign write;
  local write through Frozen or any local access through Disabled is UB; `ReservedIM` survives
  foreign accesses; `Cell` never changes.
- **Protected** (L63-73): a foreign read makes `Reserved false` into `Reserved true`; any write
  to `Reserved true` is UB; a foreign read of Unique is UB; any transition to Disabled is UB.
  This matches Miri's protected rules for initialized locations.
- **Lazy "accessed" bit.** The per-byte map stores `(protected, state)` per tag; a missing entry
  means "initial state, not toggled" (`raw.ml` L153-155, L183-184, L193). The protected flag is
  toggled only for the accessed tag itself (`raw.ml` L189-190: `protected0 || tag == accessed`),
  not for its ancestors as in Miri. In practice the protector is created by a read of the whole
  pointee through the new tag at function entry (`state/tree_state.ml` L156-163), which toggles it
  on every byte of the pointee, so I could not construct a case where this differs (inference).
- **Protectors**: every reference inside an argument value is retagged with a protector at
  function entry (`interp.ml` L96-104, via `Value_codec.ref_tys_in`), `&`/`&mut` strong and `Box`
  weak (`tree_state.ml` L142-147). Protectors end in `dealloc_stack` (`interp.ml` L112-114) by
  `unprotect`, which only clears the flag over the pointee (`state/rtree_block.ml` L842-844). There
  is **no implicit access at protector end**.
- **Deallocation**: `free` (`tree_state.ml` L812-835) calls `tb_load_untyped`, which performs a
  **read** access (`tb_access`, `rtree_block.ml` L846-848, `Borrows.State.access tag Read`),
  although the comment above it says "Freeing encurs a write access" (L821). It then fails if
  any strong protector exists anywhere in the allocation's tree, ignoring whether that tag was
  accessed at the location (`raw.ml` L143-151, citing MiniRust). So freeing through a pointer
  derived from a shared reference is not reported, unlike Miri and Kani (inference from the code;
  I did not run it).
- **Interior mutability** is decided per pointee type: `Layout.is_unsafe_cell` is true if any
  field contains an `UnsafeCell` (`layout.ml` L481-493), and then the whole shared reference gets
  `Cell` and a mutable one `ReservedIM` (`tree_state.ml` L135-140). The test scripts say so: "We
  do not support precise interior mutability" (`soteria-rust/scripts/config.py` L218), so Soteria corresponds to Miri with
  `-Zmiri-tree-borrows-no-precise-interior-mut`. A write through `&(Cell<u8>, u8)` to the plain
  `u8` would pass.
- **Wildcard / exposed provenance**: exposure is recorded per allocation in the decay map
  (`sptr.ml` L79-97). `with_exposed` (`tree_state.ml` L899-928) returns a pointer with
  `~tag:None` when the default `Permissive` provenance (`config.ml` L167-170) finds a matching
  exposed allocation. Every Tree Borrows operation on a `None` tag is skipped: `tb_load_untyped`
  (`tree_state.ml` L543-547), `borrow` (L876-878), `unprotect` (L888-889), `load`
  (`rtree_block.ml` L673-677), `store` (L734-741). There is no check that some exposed tag allows
  the access, and no foreign transition for the other tags. Strict provenance (`--provenance
  strict`) rejects int-to-pointer casts as UB instead.
- **Nondeterministic pointers** (`kani::any` of a pointer type) also get `tag:None`
  (`value_codec.ml` L760-766), so accesses through them are not checked.
- **Zero-sized**: retags, protector reads, loads and stores of size 0 skip Tree Borrows
  (`tree_state.ml` L159, L167, L548, L571), matching Miri.
- **Two-phase borrows** are retagged like other `&mut` (the `RvRef` case ignores the borrow kind,
  `interp.ml` L719-723), which is what Tree Borrows does.
- **Store coarsening**: before a store, `merge_borrows` takes the meet of the per-byte Tree
  Borrows states of all bytes in the stored range (`rtree_block.ml` L612-626, used at L733), and
  the stored range then has one state. Mixing `Cell` with a non-`Cell` state, or `Reserved` with
  `ReservedIM`, raises an OCaml failure (`raw.ml` L36-38). Taking the meet (the more restrictive
  state) makes later checks stricter, not weaker, so I expect false alarms rather than misses
  (inference).
- **Ranges and symbolic offsets**: each allocation is a tree block over symbolic byte ranges
  (paper Section 4.1; `soteria/lib/sym_states/tree_block.ml`), and each leaf carries a Tree
  Borrows map. Splitting at a symbolic offset branches with `if%sat` on the offset's position
  (`tree_block.ml` L237-256), so a symbolic index into an allocation becomes several paths.

### Mineral

TBRange (the most complete instance) has four permissions with conflicted as a payload on
Reserved (`MirLean/Memory.lean` L1022-1025), one permission per tag over one byte range (its
cover) plus a protector bit (`RTree.node`, L3011-3013), strong protectors only (a `Box` argument at
function entry is refused, L3669-3673), no interior mutability (`&Cell` is `frozen`; the decoder
writes `freeze := false`, `MirLean/Ty.lean` L890, and nothing reads it), no wildcard or exposed
provenance (int-to-pointer is `.stuck "int->ptr cast: excluded by design"`,
`MirLean/Step/Cast.lean` L715-716), no implicit access at protector end (`RTree.release`,
L3206-3223), and deallocation as a write over the freed range (L3587-3593), with a free under a
live protector caught when the frame pops. Zero-length accesses are skipped (`accRange`,
L3323-3334). Two further differences from Miri, found in the re-check: a retag performs no read
access through the parent (`mintChild`, L3375-3429, only grows the tree), and a node whose cover
does not overlap the access is not visited at all (L3083-3091), so out-of-range accesses through
a derived raw pointer are not checked at that tag. A partial overlap transitions the whole node,
which over-refuses (`Bench/Aliasing.lean` L331-334).

### What follows for users

- On the Tree Borrows rules themselves, Kani's monitor is closer to Miri than Soteria on
  deallocation, protector end, interior mutability and wildcard accesses. Soteria will accept
  programs that Miri rejects in each of these four areas; for exposed provenance and
  nondeterministic pointers it does so without any message.
- Soteria checks every byte and every pointer stored in memory, so it is not limited by Kani's
  unknown-tag cases (pointers copied by multi-element intrinsics, more than 63 live tags,
  `UnsafeCell` layouts Kani cannot locate). For heap data structures this is the larger
  practical difference.

## 2. State representation and its cost

**Kani.** `MonitorState` (`monitor.rs` L85-106) holds, for one byte (`tracked_object_id`,
`tracked_offset`), a tag count, `ancestors: [u64; 64]` and one `u64` mask per property (valid,
active, frozen, conflicted, interior, protected, strong, initialized, cell, exposed, stored).
`MAX_TAGS = 64`, `UNKNOWN_TAG = 255`, `EXPOSED_TAG = 254` (L50-59). A reborrow beyond the limit
gets the unknown tag. A function's tags are dropped when it returns unless returned, stored or
exposed (`monitor_return`, L1571-1626). Tags of locals live in ghost locals next to pointers;
tags of pointers in memory live in CBMC shadow memory (`aliasing_store_tag`/`aliasing_load_tag`,
`aliasing.rs` L402-445), with an epoch per slot and a generation counter that uninstrumented
writes (loop havoc, C calls) advance (`aliasing_forget_all`, L344). Everything is a CBMC
expression, so where paths with different numbers of retags merge, `count` and the tag values are
symbolic, and every later monitor step operates on symbolic bit positions. The RFC names this
as the main cost (RFC L241-243).

**Soteria.** Per allocation, `Raw.t` maps each tag to `{protector; parents; initial_state}`,
where `parents` is the set of the tag and its ancestors (`raw.ml` L12-16, L83). Each leaf of the
allocation's tree block holds a `tb_state`, a map from tag to `(protected, state)`
(`raw.ml` L155; `rtree_block.ml` L63). Tags are `Tag of int` from a global counter
(`svalue/ptr_tag.ml` L1-13): they are OCaml values, never solver terms. A pointer value is
`{ptr; tag : Ptr_tag.t option; size; align}` (`svalue/ext_base.ml` L44-49), so the tag travels
with the pointer through any store, load or copy of the value. Locations are concrete integers in
whole-program mode (`tree_state.ml` L38-44). Unreachable tags are collected: the maps are weak
(OCaml ephemerons) and compacted after a major GC once they grow past a threshold (`raw.ml`
L76-123). The structure test `Ptr_tag_set.mem parents tag` gives local versus foreign (L186),
which is the same ancestor-set idea as Kani's `ancestors` mask, without the 64 limit.

Concrete tags are possible because Soteria never merges paths (paper Section 7.1). The cost is
moved to path count: a branch inside a loop over a 128-bit value produced 2^128 paths in the
paper's `ctpop` example (Section 4.2.1, Fig. 4), and a symbolic offset into an allocation splits
paths at range boundaries.

**Mineral.** `TBRange` keeps one `RTree` per allocation with `Nat` tags (`MirLean/Memory.lean`
L3011-3013, L3281-3285). Pointers in memory keep their tag: each byte carries a provenance
fragment that includes the tag (`MirLean/Value.lean` L91-145), and `decodePtr`
(`MirLean/Encode.lean` L84-95) rebuilds the pointer only if the fragments agree. Everything is
concrete, so the cost is that of interpretation, not of a solver.

**What follows.** Kani's representation is small and fixed but symbolic, so its cost grows with
how many retags differ between merged paths; Soteria's is exact and unbounded per path, but every
data-dependent branch, including a symbolic offset that crosses a range boundary, multiplies the
work. Kani reports one byte per counterexample; Soteria's trace is a full concrete-tag history.

## 3. Unbounded reasoning: loops and recursion

**Kani** (the core contribution). With a loop contract, CBMC replaces the loop by one arbitrary
iteration. The instrumentation:

1. snapshots the monitor at loop entry (`aliasing_loop_entry`, `aliasing.rs` L114-140);
2. at the loop head, after CBMC's havoc, keeps the snapshot's tags, ancestors, cells and
   protectors, and lets every permission bit move only downward from the snapshot
   (`aliasing_loop_head`, L193-231: `valid` can only be cleared, `active`/`frozen`/
   `conflicted`/`initialized` only set, plus `assume`s for well-formedness);
3. keeps the *access roots*, tags that are ancestors of every tag the loop accesses through,
   valid and unfrozen (`loop_common`, L149-191, L214-217), because a local access never
   disables, freezes or conflicts a tag (`lemma_local_step_keeps`, `verus.rs` L2622);
4. resets the tag locals the loop writes to the unknown tag and adds them to the loop's write
   set (`loop_ghost_locals`, `check_aliasing.rs` L2926-2940), and forgets shadow tags in memory
   the loop may write;
5. evaluates the invariant in spec mode, where monitor calls are no-ops (`aliasing_spec`,
   `aliasing.rs` L242-245).

The Verus file proves the monotonicity facts the havoc relies on: `perm_le`/`node_le` and
`lemma_steps_monotone` (`verus.rs` L2567-2620). It does not prove that the code of
`aliasing_loop_head` allows every state the relation allows (RFC L147-148).

Function contracts: `proof_for_contract` runs the callee with the monitor; `stub_verified`
retags and protects reference arguments, havocs each `modifies` target as a write through the
argument's tag (`check_aliasing.rs` L1855-1870), and runs `requires`/`ensures` in spec mode.
Recursive functions are verified through `proof_for_contract` with the recursive call replaced by
the contract. The trusted assumption: the callee touches caller memory only through pointers
derived from its arguments (RFC L174-177).

Limits: the results so far are 10 small loops and 7 function-contract harnesses, all agreeing
with Miri on unrolled or concrete versions (RFC L232-239); loops from real code have not been
tried (RFC L294-297); the combination needs CBMC #9238 (merged, unreleased) and #9392 (open)
(RFC L181-192); a reference created inside the loop and used after it is inconclusive (it has the
unknown tag); the invariant cannot state anything about tags, since there are no aliasing
predicates yet.

**Soteria Rust: no unbounded reasoning.**

- The only analysis is whole-program symbolic testing: `exec_crate` in `analyses/wpst.ml`
  L84-157, run in `OX` mode (L108). `driver.ml` L61-71 always sets `Whole_program`; the
  `Compositional` mode in `config.ml` L214 only changes location freshness and one validity
  lint (`tree_state.ml` L33-44, L514).
- Loops are unrolled by execution. Each control-flow jump consumes step fuel (`interp.ml` L1111),
  and each branch consumes branch fuel; both are infinite by default (`config.ml` L192-200, paper
  Section 2). When fuel runs out the branch vanishes and, in `OX` mode, Soteria prints once "At
  least one branch was dropped because of fuel. The program is not fully verified."
  (`soteria/lib/symex/symex.ml` L520-532). The other branches still produce their outcome.
  `#[kani::unwind]` is ignored (paper Section 4.2.2). So a loop whose trip count is symbolic and
  unbounded either does not terminate (infinite fuel) or is cut with a warning.
- Kani's contract attributes are accepted and discarded: the macros only re-emit
  `#[kanitool::requires]` etc. (`soteria-rust/plugins/kani_macros/src/lib.rs` L15-27, L80-85),
  and the frontend consumes only `kanitool::proof` and `kanitool::should_panic`
  (`frontend.ml` L217-219). I found no other consumer of `kanitool::*` in the repository. A
  `proof_for_contract` harness is therefore not an entry point, and `requires` is not assumed.
- The Tree Borrows state supports no compositional use: the concrete instance says "Does not
  support compositionality" (`tree_borrows/concrete.ml` L1-2), and its `consume`/`produce`
  functions are over the empty types `syn = |` (L107-112, L140-145). This is the instance
  `wpst.ml` L5 uses.
- The paper places compositional Rust in future work (Section 7.2, "Polymorphic and Compositional
  Reasoning for Rust") and says the monadic approach "is also compatible with unbounded
  verification using compositional SE" (Section 1) without an implementation for Rust.
  Bi-abduction exists only in Soteria C (Section 5.1), which has no Tree Borrows.

So Soteria Rust cannot verify a loop with an unbounded trip count, or a recursive function on
unbounded input, free of aliasing UB. It explores all paths of bounded programs exactly.

**Mineral.** No unbounded reasoning at Tree Borrows. Executions under `TBTree`/`TBRange` are
fuel-bounded concrete runs (`MirLean/Run.lean` L70-75; fuel 500 to 1200 in the suites). The
loop rules (`sym_vcgen` invariants, `docs/sym_vcgen.md` L285-310, and the σ-generic
`Ensures.loop`, `MirLean/Ensures/Loop.lean` L23-56) run with `Mem := BasicMemory`, which does no
aliasing checks, or are never instantiated at a Tree Borrows instance; whole-program `Ensures`
needs `EndCallIdentity`, whose only instance is `BasicMemory` (`MirLean/Memory.lean` L867). I
found no recursion rule.

## 4. Compositionality: summaries and the borrow state across calls

- **Kani.** Across real calls, tags pass through a call-state buffer of up to 8 argument tags
  and 4 return tags (`aliasing.rs` L32-33, L680-718, L754-838); protectors start at entry and end
  at return with the implicit access. Across `stub_verified` calls, the summary is the retag and
  protection of reference arguments, a write access through each argument for each `modifies`
  target, and shadow-tag invalidation for the targets (RFC L165-179). Nothing in the contract
  syntax mentions tags.
- **Soteria Rust.** Calls are always inlined by execution (`interp.ml` L1271-1288 allocate the
  callee's stack, protect arguments, run the body, unprotect). No summaries.
- **Mineral.** Tree Borrows state crosses calls only by execution: retag of top-level arguments
  at entry (`Step/Terminator.lean` L249-268), protectors in `FrameExtra.prot`, release in
  `endCall`, also on unwind. The only rule that uses a function contract at a call site,
  `callBasicMemoryLocal` (`Ensures/Rules/Call.lean` L428), is `BasicMemory`-only.

## 5. Soundness story

**Kani.** A harness that verifies has no execution, within the unwinding bounds or contract
abstraction, that breaks the listed rules; Kani's default unwinding assertions make an
insufficient bound a failure. Anything the monitor cannot follow gets the unknown tag, and an
access through it to the tracked byte fails with "Kani's aliasing checks do not know which
reference this pointer was derived from" (RFC L77-85). Foreign calls that receive pointers,
other than modelled C functions, are unsupported. Trusted: the specification (a transcription of
Miri's `perms.rs` and tree code), the instrumentation, the wrappers in `aliasing.rs`, the claim
that dropped tags are unreachable, the loop-head havoc code, the stub assumption, Verus and CBMC
(Verus README, "What is not proved"). Mechanized: Verus proves each monitor function against the
abstract tree specification with no `assume`, `admit` or `external_body`. The RFC says 131
verified obligations; the Verus README says "126 verified, 0 errors" (I did not run Verus).

**Soteria.** The paper proves that `bind` and `branch_on` preserve OX/UX soundness of the
symbolic execution monad (Section 6, Theorem 6.1, proof in Appendix E). That is a statement
about the library, conditional on each client being sound. Nothing is proved about the Rust
interpreter, its memory model or its Tree Borrows code. Outcomes are `Ok`, `Error` or `Fatal`
("unknown", exit code 2) (`analyses/outcome.ml`); an unsupported feature raises `Gave_up` and the
entry point is reported as "an unsupported feature was reached" (`wpst.ml` L57-60). So for
unsupported features Soteria has the third outcome that RFC 0016 lists as an open question
(RFC L286-288). It passes without a Tree Borrows check in three situations: pointers without a tag
(int-to-pointer under the default permissive provenance, nondeterministic pointers), paths cut by
fuel (a warning only), and the semantic differences in section 1. Solver `UNKNOWN` is treated as `SAT` in OX mode
(Section 6), which keeps paths.

**Mineral.** Lean kernel checks the proofs, but no general theorem about Tree Borrows exists:
the transition tables are pinned by concrete `decide +kernel` tests, and the only universally
quantified facts are that the unprotected protected-step equals the plain step, that empty ranges
overlap nothing, and that the tag layer leaves data unchanged (`AddrInt/LawsBasic.lean`
L736-972). No monotonicity lemma and no refinement against Miri or any specification. When the
layer cannot track something it either refuses with a named message (Box protector,
int-to-pointer, pointer-to-non-pointer transmute) or returns `.ok` without a check (pointer
without provenance, allocation without a tree, zero length, address below the base, retag whose
parent tag is absent: `Memory.lean` L3324-3352, L3377-3382, L3418). An access through a tag that
has no node is foreign at every node and is never refused on its own account (inferred from
`RTree.access`). Trusted: the custom `mirjson` rustc extractor (not Charon), `Json.lean`, rustc
layouts and the oracle harness (`docs/DESIGN.md` L577-590).

## 6. Validation against Miri and evaluation on real code

**Kani** (RFC L203-243, and the local result file
`/local/home/felisous/exp/alias/miri-corpus/results-0e902a603-patched.csv`, which I tallied and
which matches the RFC): 165 files ported from Miri's `tests/{pass,fail}/*_borrows`; 77 both UB,
57 both pass, 0 disagreements, 19 inconclusive (13 where Miri says UB, 5 pass, 1 Miri error), 9
thread tests and 1 timeout (`interior_mutability.rs`), 2 compile errors. Median Kani time 5.4 s;
the timeout is 900 s. That CSV is from commit `0e902a603` (2026-10-25), before the contracts work;
I do not know whether it was rerun on `771c23210`. verify-rust-std: Challenge 9 24/24, 11
292/292, 14 190/190, 6 90/96 (3 real UB in the harnesses, fixed in #5108), 13 0/14 (out of
memory); 10 to 20 times slower than without the checks.

**Soteria** (paper Section 4.2.1): 509 Miri tests (commit `ec775c1`), with stacked-borrows,
concurrency, FFI, SIMD and other directories excluded (`soteria-rust/scripts/test_exclusions.py`
L153-260); Soteria passes 420, fails 61, unsupported 14, timeout 14 (9 s timeout). Tree Borrows
is on by default for the Miri suite (`-Zmiri-tree-borrows` is dropped from test flags because "We
always use tree borrows!", `scripts/config.py` L216). Four Tree Borrows tests are excluded as
concurrency (`fail/tree_borrows/spurious_read.rs`, `fail/tree_borrows/reservedim_spurious_write.rs`,
`pass/tree_borrows/spurious_read.rs`, `pass/tree_borrows/read_retag_no_race.rs`), and a test
whose Miri flags include `-Zmiri-disable-stacked-borrows` runs with `--ignore-aliasing`
(`scripts/config.py` L312-314). The paper gives
no breakdown for the Tree Borrows tests, and the failure explanation names other UB classes
(argument/return overlap, `&dyn` upcasting). On the Kani suite, Soteria ran with
`--ignore-aliasing` "as Kani does not check for them" (Section 4.2.1; `scripts/config.py`,
L156). The DS suite (72 tests over `Vec`,
`LinkedList`, `BTreeMap`, ...) runs with Tree Borrows on, all 72 in 6.6 s (Section 4.2.2). The
real-world evaluation (finetime, 237 tests) is about panics and arithmetic, not aliasing. A
potential UB in `hashbrown` found with AI-written tests led to a merged fix
(rust-lang/hashbrown#692); the paper does not say whether it was an aliasing violation. Dedicated
Tree Borrows unit tests: 9 files in `soteria-rust/test/cram/treeborrow.t/`.

The Soteria paper's Kani baseline is commit `6c2c4f0` without aliasing checks, and its statement
that Tree Borrows "remains entirely beyond the reach of Kani" (Section 1) predates this work.

**Mineral.** `lake exe soundcheck --all` runs every suite under both Tree Borrows columns. The
dated reading of 2026-09-01 (`Driver/SoundCheck.lean` L1211-1215): `TBTree` 310 cases, 287 agree,
19 stuck, 4 UB; `TBRange` 314 cases, 288 agree, 18 stuck, 8 UB; no misses or divergences. The
oracle is Miri with Stacked Borrows (`tools/miri_oracle.py` L538-559 refuses
`-Zmiri-tree-borrows`), and a Tree Borrows UB verdict on a program that Stacked Borrows runs is
routed to STUCK (`sigmaValueVerdict`, `Driver/SoundCheck.lean` L147-163). The Tree Borrows UB
witnesses are hand-annotated. The aliasing suites are small (alias 10, aliasub 6, protect 18,
rangesplit 2), and the import of Miri's own tests skips the `-Zmiri-tree-borrows` ones
(`tools/import_miri_tests.py` L203). These runs are compiled execution, not kernel-checked.

## 7. Performance and scalability

- **Kani.** Cost grows with symbolic tag counts after merges; 10 to 20 times slowdown on the
  verify-rust-std challenges; Challenge 13 (loops over nondeterministic-length strings) out of
  memory; the recursive UB contract case needs about 10 GB (RFC L203-243). The one-byte
  restriction keeps state size constant in program size.
- **Soteria.** Tree Borrows operations are concrete OCaml map operations, so their cost per step
  is small and independent of the solver. Path explosion is the limit. The paper reports
  Soteria faster than Kani on heap-heavy code (BTreeSet insertion n=3: 13 paths in 2.09 s versus
  Kani's 50M-variable SAT instance in 691 s; Section 7.1, Appendix C) and slower on branchy
  bit-level code (`ctpop`, Section 4.2.1). It gives no numbers with and without Tree Borrows, so
  the cost of the aliasing checks alone is not reported.
- **Mineral.** Concrete interpretation, one path per input. The recorded cost figure is for
  kernel evaluation: a failing `decide` at `TBTree` took 26.3 s and 30.1 GB against 0.76 s and
  1.57 GB at `BasicMemory` (`docs/DESIGN.WS15.md` L346-347).

## Mineral

Re-check of `mineral-tree-borrows.md` (done by reading the clone at `b4a50251`, not by building):

- Confirmed: the data structures, the feature table, the theorem list, the "not present" list,
  the statement that verification (WP, Ensures, Noether, sym_vcgen) runs only on `BasicMemory`,
  and the Stacked Borrows oracle.
- Wrong: `slice_len_call_at_TBTree` (`Bench/SliceLenContract.lean` L249-288) does not use a
  concrete tree; the state and memories are universally quantified, with retag and `endCall`
  success as hypotheses. It still reasons about no borrow state.
- Line drift: `mintChild` is L3375-3429; `releaseProts` L3463-3487; the `freeze := false` write is
  `Ty.lean` L890; the bridge note now concerns 9 theorems, not 7.
- Missed: a third instance, `TBMemory` (`Memory.lean` L950-1005), that only renumbers tags and
  checks nothing; retags perform no read; out-of-cover accesses are not checked at that node;
  `accRange` also falls through for zero length and addresses below the base; `TBTree.grow`
  mints an orphan tag when the parent is missing (L1210-1216); Tree Borrows UB on programs that
  Stacked Borrows runs is graded STUCK; there are more concrete TB benches
  (`Bench/ConstAlloc.lean`, `Bench/AddrIntGate.lean`, `Bench/AddrIntNegativeMatrix.lean`).

For users: Mineral's Tree Borrows is a test oracle column for concrete runs, not a verification
feature. It is the weakest of the three on semantics coverage, and its evidence of agreement
with Tree Borrows is a few hand-labelled cases.

## Where the others are stronger than Kani

Soteria:

1. Every byte is tracked, and the state is exact per path. Kani's single tracked byte is
   complete for "some byte violates", but counterexamples show one byte and the check pays for
   the nondeterministic choice in every access.
2. Tags are part of pointer values, so pointers inside `Vec` buffers, linked structures,
   closures and values moved by `memcpy` keep their tags. Kani's shadow tags handle single
   stores and loads, but multi-element copies of pointers lose them, and some layouts force the
   unknown tag.
3. No tag limit, and tag garbage collection by reachability. Kani drops a function's tags at
   return, but a long-running loop body or many live references can reach 64.
4. No symbolic tag counts: on heap-heavy bounded harnesses it is reported to be much faster.
5. A third outcome for unsupported features.
6. It runs most of Miri's test suite (509 tests) as a regression corpus, not only the borrow
   directories.

Mineral: tags are part of the byte-level provenance of stored pointers, so (like Soteria) it
has no shadow-memory staleness problem; and its proofs are kernel-checked, although none is about
Tree Borrows. On Tree Borrows I found nothing where it is stronger than Kani.

## What we could learn or adopt

1. **A third result.** Soteria's `Ok`/`Error`/`Fatal ("unknown")` outcomes with exit code 2
   (`analyses/outcome.ml`) are a working precedent for the RFC's `UNDETERMINED` question.
2. **Tag numbering that does not depend on the path.** Kani's main cost is symbolic tag counts
   after merges. Soteria avoids it by never merging. A CBMC-friendly alternative: give tags
   created at a given retag site a value that does not depend on how many retags happened on the
   path (for example a per-site slot, with a fallback to the counter for sites inside loops or
   recursion), so that merged paths agree on tag values more often. This is an idea, not
   something Soteria does.
3. **Reachability-based tag reclamation.** Soteria compacts its tag maps once tags become
   unreachable (`raw.ml` L76-123). Kani only drops a returning function's tags. Dropping the tags
   of dead ghost locals inside a function (for example at `StorageDead`) would push back the
   64-tag limit.
4. **Run more of Miri's suite.** Soteria runs 509 Miri tests with an exclusion list that states
   a reason per file (`scripts/test_exclusions.py`). Kani runs 165 borrow tests. Running the
   `tree_borrows`, `both_borrows` and pointer-provenance directories with a reasoned exclusion
   list would test the instrumentation on more code shapes.
5. **Fuel warnings.** Soteria warns when a path is dropped for lack of fuel. Kani's unwinding
   assertions already fail in that case; nothing to adopt, but worth stating in the comparison
   that Soteria's default (infinite fuel) can run forever on unbounded loops.
6. **From Mineral:** named refusals for each unmodelled case, and the reflexive-transitive
   `frame` relation of its loop rule (`Ensures/Loop.lean` L23-56), which is the shape of Kani's
   monotone loop-head relation and would be the natural form for a future `can_read`/`can_write`
   predicate API.
7. **Things not to adopt.** Soteria's treatment of untagged pointers (silently unchecked) and of
   deallocation (a read) would make Kani unsound with respect to Miri. Its per-type interior
   mutability is coarser than Kani's per-byte masks.

## Open uncertainties

Claims I could not verify from a primary source, or that rest on inference:

- Soteria source: the original `soteria-tools/soteria` is gone; I read `filipeom/soteria` at
  `1a4839df` (2026-09-18). I assume it is a faithful copy of upstream at that date; the paper's
  artifact (Zenodo 10.5281/zenodo.19080424) was not consulted.
- Soteria paper: read from arXiv v6, not the ACM version; section numbers may differ slightly.
- Soteria behaviour I derived only from code, not by running it: dealloc through a pointer
  derived from `&T` is not reported; accesses through int-derived and nondeterministic pointers
  are unchecked; `&(Cell<u8>, u8)` writes to the plain byte pass; the store-time meet gives false
  alarms rather than misses; the protector toggle on the accessed tag only never differs from
  Miri in practice; a pointer split into bytes by a partial access is decayed to an integer
  (`rtree_block.ml` L96-101) and so loses its tag.
- Soteria Tree Borrows accuracy on the Tree Borrows subset of the Miri suite: the paper gives no
  breakdown, and I did not run it.
- Soteria's `hashbrown` finding: whether it was an aliasing violation.
- Kani: the end-to-end behaviour of weak protectors, protector-end accesses and deallocation as a
  write (code read, tests not run); whether `&dyn` receiver tags now work, contrary to the RFC;
  the Verus obligation count (RFC 131, README 126; Verus not run); whether the Miri corpus
  numbers were rerun after commit `0e902a603`; all verify-rust-std and contract numbers, which
  come from the RFC only.
- Kani: that the loop-head havoc code admits every state of the monotone relation (stated as
  unproved in the RFC).
- Mineral: the soundcheck numbers are the authors' dated reading (2026-09-01), not rerun; Miri
  polarities in docstrings are the authors' measurements; that no Tree Borrows loop or recursion
  proof exists rests on grep; the theorems were not compiled; the extractor source is not in the
  clone.
- Miri semantics used as the reference (retag as a read through the parent, per-location
  accessed bit set for ancestors, protector-end access, precise interior mutability, wildcard
  rules): from my knowledge of Miri's Tree Borrows and from Kani's transcription in `verus.rs`,
  not re-read in Miri's source for this report.
