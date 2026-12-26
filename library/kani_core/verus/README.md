# Verus proof of the aliasing monitor

`aliasing_monitor.rs` proves that the transition core of Kani's aliasing checks
(`kani_aliasing_monitor!` in `../src/aliasing_monitor.rs`) implements Tree Borrows' rules at one
memory location, as Miri implements them (`miri/src/borrow_tracker/tree_borrows`) and as this file
restates them.

The proof is about the code Kani runs. This crate includes `../src/aliasing_monitor.rs` and
expands the macro, so Verus verifies the same functions Kani compiles into its library. Their
specifications and proof calls are attributes and statements behind `cfg(verus_keep_ghost)`,
which only Verus sets; Kani's build ignores them.

## Running

With Verus 0.2026.10.04.426d8b0 (Rust 1.98.1):

```
verus library/kani_core/verus/aliasing_monitor.rs
```

Expected: `verification results:: 207 verified, 0 errors`. Nothing in the proof is assumed, admitted or
`external_body`.

## The watched-tag monitor

`watched_monitor.rs` is a second crate. It includes `aliasing_monitor.rs` as a module, unchanged,
and proves that the watched-tag monitor (one byte, one tag `w`, one protected tag `t`, two bits
per pointer, `w` and `t` chosen lazily behind latches) rejects a run exactly when the tree
semantics of `AbsState` does:

- `theorem_no_false_alarm`: for every choice of `w` and `t`, if the tree accepts a run, the
  watched monitor reports no undefined behavior;
- `theorem_complete`: if the watched monitor accepts a run for every choice, the tree accepts it;
- `theorem_exact`, `theorem_same_event`: when no pointer is exposed, both reject at the same
  event with the same verdict. With exposure, the watched monitor fails closed on accesses
  through pointers created from integers.

Its Part 8 shows that the results `kani_aliasing_monitor!` decides are those of that semantics.

```
verus library/kani_core/verus/watched_monitor.rs --verify-root   # 100 verified, 0 errors
```

Nothing in it is assumed, admitted or `external_body`.

### The Rust watched-tag monitor

`watched_impl.rs` and `watched_compose.rs` prove that the Rust watched-tag monitor
(`kani_aliasing_watched_monitor!` in `../src/aliasing_watched_monitor.rs`) implements this
monitor. They rely on the `verus_spec` attributes and `proof!` blocks of that file, behind
`verus_keep_ghost` like the tree monitor's.

- Part A (`watched_impl.rs`): every transition function computes a spec function.
- Part B (`watched_compose.rs`): a slot's fields encode a tree node, and `watched_slot_check`,
  `watched_slot_step`, `watched_slot_fill` and `watched_slot_unprotect` are Miri's transitions
  of that node.
- Part C (`watched_compose.rs`), in runs without pointers created from integers (pointers may
  be exposed):
  - `theorem_code_follows`: on every prefix the tree accepts, the code reported `OK` at every
    event; its view of the slots `W` and `T` is the watched monitor that watches `W`'s tag as
    `w` and `T`'s as `t` (with the code's choices), its view of `T` and `W` the monitor that
    watches them the other way round; at the next event the code reports what the first
    monitor reports.
  - `theorem_code_no_false_alarm` and `theorem_code_same_event`: if the tree accepts a prefix,
    the code reports `OK` on it, whatever its choices; at the next event, the code reports
    undefined behavior only if the tree does, and unsupported only if the tree does.
  - `theorem_instr`: the same, for the calls an instrumentation makes, under the
    instrumentation's assumptions A1 to A4 as preconditions (`a1_retag`, `a2_end`, `a3_tags`,
    `a4_expose`).
  - `theorem_exact_noint` (spec level): in such runs the watched monitor of Part 2 accepts every
    run the tree accepts, for every choice, even with exposed pointers.

### Pointers created from integers

`watched_wild.rs` (Part D) proves facts of the tree semantics that the watched-tag monitor's
handling of wildcard accesses relies on, for any number of exposure slots:

- `lemma_ti_run`, `lemma_root_run`: the invariants hold on every accepted run, wildcard accesses
  included; the root stays Active and above the allocation's tree.
- `theorem_facts`: in the allocation's tree, no tag unrelated to a protected initialized tag is
  Active, and no tag unrelated to a protected Active tag is initialized unless Disabled or an
  interior-mutable Reserved.
- `theorem_skipped_end`: so a skipped protector end changes an unrelated tag of that tree only
  by disabling it while not initialized, or by making a protected Reserved conflicted.
- `a5_frames`, `lemma_a5_unprotected`: the instrumentation's frame discipline, and its
  consequence.
- `theorem_wild_slots`: for any set of watched tags holding every exposed tag but the root, the
  wildcard decision computed from them is the tree's on them.
- `theorem_tw`: watching `t = w` rejects as undefined behavior what watching no `t` does.

That the code's slots compute that decision is `watched_kwild.rs` (below, theorems 14 and 15).

### The monitor with `k` exposure slots and its mask code (Kani's default)

- `watched_kspec.rs`: the monitor with `k` exposure slots (six slots `W`, `T`, `E1` .. `E4`, and
  the code tags: the mask of the slots above for a tag no slot holds, `0x40 | anc` for a slot's
  own reference, `0x80 | anc` for a `Cell` below one and `0x80` for a `Cell` below the root,
  `0xC0 + i` for wildcard tree `i`) as spec functions on one state, `KState`, whose slots have
  Part A's type `WatchedSlot`, so Part B's slot lemmas apply to each.
- `watched_kcompose.rs` (Part C for `KState`): `theorem_kcode_follows`,
  `theorem_kcode_no_false_alarm`, `theorem_kcode_same_event`, theorems 5 to 7 for any `k`.
- `watched_impl_m.rs` (Part A for the mask code, `kani_aliasing_watched_monitor_m!`): every
  function computes a transcription spec function; each transcription is the `KState` function
  on the view that reads bit `j` of every mask as slot `j`; a run of the mask code's entry
  points (with any hints) is a run of the `KState` monitor on the view. So
  `theorem_mcode_follows`, `theorem_mcode_no_false_alarm` and `theorem_mcode_same_event` hold
  for the code Kani runs. It needs the `verus_spec` attributes in
  `../src/aliasing_watched_monitor_m.rs` and `_k.rs`.
- `watched_kloop.rs`: the per-slot steps of the loop-contract argument (the snapshot is a head
  state; a slot the latch accepts is a head slot; a failing `usable` check stays failing), and
  `theorem_khead_cover` (theorem 21, code level): if the latch check passes (with the `lost`
  condition), the state where an iteration ends has a head state that passes the head's check
  and stands for it. The roots give four masks: `common`, `writers`, `may_activate`, and
  `inits`, the slots an access of the loop at the tracked byte may be local to (the ancestors of
  the roots that reach it; for a loop inside another one with a contract, Kani keeps only those
  of the outer loop's `inits` too). The theorem holds for any masks: a protected slot outside
  `inits` keeps the head's initialization, and the latch check fails if an iteration
  initialized it. A Reserved slot with interior mutability that no write of the loop may be local to
  (outside `may_activate`, read from the snapshot: `krim`) stays valid at the head, as the
  writers' slots do: foreign accesses leave it as it is, and only a local write, which makes it
  Active, lets a later foreign write disable it; the latch's `lost` condition fails an iteration
  that disables it.
- `watched_kloopr.rs`: `theorem_kloop_cover` (theorem 21 along runs): in any run, at every end
  of an iteration whose latch check passes, on a prefix the tree accepts, the head covers the
  state; the slots filled at entry move forward by the code's steps alone (`lemma_kfw_run`).
- `watched_kcontract.rs`: one event of a loop's contract run against the unrolled run, without
  exposure slots (`k = 0`) and without pointers created from integers. The contract run's code
  runs from the head state, with the tags earlier iterations created unknown and any pointer
  possibly reset to the unknown tag (`cstep`); `lemma_csim_step`: if the contract run reports
  `OK` at an event, so does the unrolled run, and the relation `crel` (the same known tags, the
  same slots up to `ksim`, a slot holding a tag the contract run does not know free in it and
  unprotected or not initialized in the unrolled run) holds after the event.
- `watched_kcontractr.rs`: the same along runs: `lemma_cseg` (a segment), `lemma_chead` (the
  head, from theorem 21 along runs), `lemma_clatch` (the latch check), `lemma_crun_exists`, and
  `theorem_kcontract` (theorem 22): some instance reports the tree's violation (theorem 20) and
  Kani's contract check catches it: before the loop; or every contract run from the head of its
  iteration reports at it or before it; or the contract run of the iteration whose latch check
  fails first reports in it or fails that check.
- `watched_kcontract6.rs`: one event of a contract run with exposure slots (`k >= 1`): the
  relation `crel6` is `crel` but for the exposure slots, which are filled alike, and when filled
  hold the same tag, known to the contract run, with the same ancestors and exposure (their
  permission bits may differ: without pointers created from integers no verdict reads them);
  `lemma_csim_step6`; an exposure the contract run makes through the unknown tag, against no
  event of the unrolled run, keeps the relation (`lemma_csim_mixed6`).
- `watched_kvirt.rs`: the virtual run `cvirt`: the run with some exposures replaced by no event
  (the protector end of a tag that does not exist); its tree is the run's but for exposure flags
  (`tsim`, `lemma_tsim_run`).
- `watched_kwt.rs`: two instances whose choices agree on `W` and `T`, one on the run and one on a
  virtual run, have the same `W`, `T` and `any_write` and the same verdicts (`lemma_cwt_run`).
- `watched_kcontract6r.rs`: `theorem_kcontract6` (theorem 23, any `k`). For each iteration and
  resets, the virtual run keeps the exposures before the loop and those the iteration's contract
  run can see (of tags it knows, through pointers it did not reset); theorem 19's instance on
  it, with the `W` and `T` targets of the `k = 0` instance, has the exposure slots the contract
  check needs, keeps them unchanged from the entry to the head (`lemma_cv_still`), and reports
  where the `k = 0` instance does. The head takes `W` and `T` from that instance and the exposure
  slots from the snapshot (`chead6`, `lemma_chead6`); the contract run is built step by step
  (`crun_st`) and stays related while it reports `OK` (`lemma_cseg6_step`). The check has the
  loop's `usable` clauses (`Action::LoopUsable`, which Kani adds only with
  `KANI_ALIASING_LOOP_USABLE=1`): the head assumes them and the latch checks them (`klatch_u`);
  the two instances have the same `W` and the same `W` bit in every code (`lemma_cwbit_run`), so
  they agree on them. The theorem holds for any clauses that name tags older than the loop's
  entry, none included: with none, the head assumes nothing more and `klatch_u` is the latch
  check (`kusable_ok` of no clause holds), which is Kani's default check. Conclusion
  (`ccaught6`): Kani's contract check has a path that reports: the run before the loop; or, for
  any resets, a path through the head of the violation's iteration that reports at it or before
  it; or one through the iteration whose latch check (with the `usable` clauses) fails first
  that reports in it or fails that check. A path starts the iteration from the run before the
  loop: CBMC's first iteration, which Kani's check runs before it, is not part of it (see "What
  is not proved").
- `watched_kframes.rs`: the frame model, the run's calls (`Frame`: entry, body, return) as the
  instrumentation makes them (`frames_ok`): calls nest; only an entry retag protects; a return
  ends the protector of every tag of its frame's entry that is still protected, and a protector
  ends only there. A call's entry starts with the caller's protections of the places the call
  passes in place and of the arguments it retags at its own type, and its return ends with the
  ends of those protectors, before the call's
  destination is written. A loop's heads are in one frame's own code (`fheads`). From it follow A5
  (`lemma_frames_a5`) and the hypotheses of theorems 22 and 23 on the loop, L2 (no event of the
  loop ends the protector of a tag older than its entry, `lemma_frames_cl2`) and L4 (at each
  head, the tags created since the entry are unprotected, `lemma_frames_cl4`). Theorems 18, 19,
  20, 22 and 23 hold with the frame model in their place (`theorem_kno_false_alarm_frames`,
  `theorem_kcomplete_frames`, `theorem_kcomplete_noexp_frames`, `theorem_kcontract_frames`,
  `theorem_kcontract6_frames`). `lemma_frames_example`: a run with a protected call has frames.
- `watched_kloops.rs`: the pieces for paths of the check that enter several loops, without
  exposure slots. A later loop's snapshot is a state of the check, not of the unrolled run:
  `theorem_khead_cover_rel` (theorem 24, theorem 21 for such a snapshot: its filled slots stand
  for the unrolled run's snapshot, `ksim`, and have the head's consistency, `khc`); the check's
  states keep `khc` along contract runs (`lemma_ckhc_seg`: an event changes a filled slot it
  disables only in its validity, `initialized` and `active`, and a local access to a disabled
  slot needs it unprotected, which the unrolled run's slot gives); the head along runs
  (`lemma_chead_rel`, with L2, L4, the latch check against the check's snapshot, and no slot
  dead at the entry come back, `cnorevive`); and a slot dead at the entry that comes back is
  reported (`lemma_crevive_seg`: the first initialization of a tag that is not a `Cell` is an
  access, a deallocation or a reading retag through a tag below it, `lemma_first_init`, which
  the check reaches through the unknown tag).
- `watched_kloopsr.rs`: `theorem_kcontract_multi` (theorem 25, several and nested loops, `k =
  0`). The run's loop executions `lx`, placed by `lp` at top level or inside one iteration of
  another, in order (`lx_ok`), each with L2 and L4. A path of the check (`cfrom`) runs the code
  from a state in a context (the run, or an iteration): to the next execution's entry, where it
  takes the snapshot; then from the head state at the head its plan picks, through that
  iteration up to its latch check, or, at the last head, on after the execution. Conclusion:
  some instance reports at `m` (theorem 20) and, whatever pointers the paths reset, some plan's
  path reports or fails a latch check (`ccatch`). The case analysis (`lemma_cmain`,
  `lemma_cloop`): at each execution the path reaches, the head of the goal's iteration if the
  heads before it are good, else the iteration before the first bad head, whose goal becomes
  its latch check or the first initialization of the slot that came back.
  `theorem_kcontract_multi_frames`: the same with the frame model.
- `watched_kloops6.rs`: the exposure slots' permission bits along the check's paths with
  exposure slots (`k >= 1`). A head takes the exposure slots from its snapshot, so they can lag
  behind the unrolled run's, and a later head's check still reads them. Each filled exposure
  slot of the check against its tag's node in the tree (`ce_j`, `cE`): the head's consistency,
  the node's protector, and the node of a conflicted slot rejects a local write (`ce_ok`). Every
  event of the check related to the unrolled run (`cev_pre6`), which the tree accepts, keeps it
  (`lemma_ce_step6`: the two runs' masks agree on the exposure slots, and the end access of
  `W`'s and `T`'s own references happens in the check exactly when in the tree); so do the
  events of iterations the path skips, with L2 (`lemma_ce_tree_run`). With it the check's
  states keep the head's consistency (`lemma_ckhc_step6`). The head of a loop whose snapshot is
  a state of the check, with exposure slots (`lemma_chead_rel6`): `W` and `T` take the unrolled
  run's choices at the head (theorem 24, with the latch check of `W` and `T`, L2, L4 and
  `cnorevive`), the exposure slots the snapshot's own; when the unrolled run's exposure slots at
  the head are those at the entry (`cestill`), the head state passes the head's check, is related
  to the unrolled run (`crel6`), and keeps `ckhc` and `cE`. `lemma_cstep_all6`: one event keeps
  `crel6`, `cE` and `ckhc`.
- `watched_kpath6.rs`: what a path of the check through several loops with exposure slots
  knows, and the plan of heads. What the check knows (`kn_run`): the tags it knew, and the new
  tags of retags through pointers it knows and does not reset; at a head, only those older than
  the loop's entry (`kn_head`). The plan (`cplan`) makes theorem 25's choices from the `k = 0`
  instance and that knowledge alone: at each loop execution the path reaches, the head of the
  goal's iteration if the heads before it pass the latch check and the `usable` clauses against
  the snapshot as the check has it (`cproj`) and no slot dead at the entry comes back
  (`cgood_k`); else the iteration before the first head that fails, whose goal becomes that
  latch check or the first initialization of the slot's tag (`cgoal_bad`). The exposures the
  plan's path sees (`ckw`: of tags it knows, through pointers it did not reset) are of tags it
  knew or created (`lemma_ckw_known`).
- `watched_kinst6.rs`: theorem 19's instance on the virtual run that keeps any set of
  exposures, with the `W` and `T` of the `k = 0` instance (`lemma_kinst_keep`).
- `watched_kmulti6.rs`: the check's paths through several loops with exposure slots
  (`cfrom6`): theorem 25's, with each event possible in the instrumented program (`cfeas`),
  heads that take the exposure slots from their snapshot (`chead_x6`) and assume the `usable`
  clauses, and latch checks that check them (`klatch_u`). The path's virtual run keeps the
  exposures the plan's path sees (`ckeepP`, `cvP`); the setting (`cset6m`) has theorem 19's
  instance on it and the check's choices from it. Along a part of the path (`cat6m`): `crel6`,
  `cE`, `ckhc`, and what the check knows. One event keeps them (`lemma_cev6m`): an exposure the
  path sees is one the virtual run keeps, so the check's exposure slots, which follow the
  instance's, make it possible; any other is through the unknown tag, which is always possible.
- `watched_kmulti6s.rs`: a segment of such a path keeps these facts while it reports `OK`
  (`lemma_cseg6m_run`), gives no exposure slot to a tag it does not know (`lemma_cnope`), and
  reaches its goal: the instance's report (`lemma_creport6m`), a latch check
  (`lemma_clatch6m`), or the first initialization of the tag of a slot that came back, through
  the unknown tag (`lemma_crevive6m`).
- `watched_kmulti6r.rs`: the case analysis along the plan. The head conditions the plan reads
  of the `k = 0` instance are those of the instance on the virtual run against the check's
  snapshot (`lemma_cgood_tr`); a head the plan picks passes the head's check and the `usable`
  clauses (`lemma_chead6m`, from `lemma_chead_rel6`), whose hypothesis `cestill` the path's
  virtual run gives: the instance's exposure slots stay unchanged over the iterations the path
  skips (`lemma_cestill6m`: the virtual run keeps no exposure there, and the instance gives no
  tag created there an exposure slot, since the path never sees such a tag exposed). The
  recursion (`lemma_cmain6m`, `lemma_cloop6m`) follows theorem 25's.
- `watched_kmulti6t.rs`: `theorem_kcontract_multi6` (theorem 26, several and nested loops, any
  `k`, with the `usable` clauses `us(i)` of each loop execution). For any resets, the plan from
  the `k = 0` instance fixes the path's virtual run; theorem 19's instance on it reports where
  the `k = 0` instance does, and the check takes its slot choices from it. Conclusion
  (`ccatch6`): whatever pointers the paths reset, some path of the check reports. The path
  meets every assumption of the check (each exposure's, each head's and each `usable`
  clause's), the check never sets `lost` (no wildcard tree starts), and the path ends at a
  verdict that is not `OK`: at or before the `k = 0` instance's report, at the first
  initialization of a tag the check does not know (through the unknown tag), or at a failing
  latch check. The last two, and any verdict through the unknown tag, fail closed: Kani reports
  them as undecided. `theorem_kcontract_multi6_frames`: the same with the frame model. As in
  theorem 23, a path jumps from a loop's entry to the head it picks: CBMC's first iteration of
  each loop, which Kani's check runs first, is not part of it (theorem 29 adds it).
- `watched_kdfcc.rs`: `theorem_kcontract_dfcc` (theorem 27, one loop, without exposure slots, as
  CBMC runs the check). CBMC checks a loop with a contract in two passes: the base pass runs the
  head and the first iteration from the state where the loop starts; after it, `STEP` havocs
  the loop's write set, and the step pass runs the head and one iteration from the havocked
  state (the code after the loop is reached from it). A path of theorem 23 through a later head
  is a step pass, which runs only after the base pass. The base pass can always be run to a
  report or to its latch (`lemma_cbase_exists`): without exposure slots no exposure stops a run,
  the head can take the snapshot as it is (`lemma_khead_snapshot`, which passes the head's check
  and the `usable` clauses), and a contract run exists for any resets (`lemma_crun_exists`). Its
  latch check then fails, which is a report, or passes, and the step pass follows; the base
  pass's slot choices are for tags the first iteration creates, which the step pass never meets,
  and the head forgets its effects. Conclusion (`ccaughtd`): under theorem 23's hypotheses, for
  a start without exposure slots and any roots of the two passes, whatever pointers the two
  passes reset, Kani's check as CBMC runs it reports: before the loop, or the base pass reports,
  or it passes and theorem 23's path through the violation's iteration (or the iteration whose
  latch check fails first) reports.
- `watched_kdfccm.rs`, `watched_kdfccr.rs`: `theorem_kcontract_multi_dfcc` (theorem 28, several
  and nested loops, without exposure slots, as CBMC runs the check). A path of the check
  (`cfromk`) is theorem 25's with three changes. The roots of a loop execution are a function
  `rts(i, de)` of the state `de` where the path enters it. The head assumes the execution's
  `usable` clauses and the latch checks them (`klatch_u`). And a path that takes a head `h >= 1`
  of an execution first runs its base pass: the head, with the snapshot itself as the head state
  (`lemma_cbasek`: it passes the head's check and the `usable` clauses), and the first iteration,
  with the executions inside it, up to its latch check. The base pass reports or fails its latch
  check, or passes it, and then the step pass from `h` follows. Inside a base pass that passes,
  the path leaves every execution at its last head. The case analysis (`lemma_cmaink`,
  `lemma_cloopk`) is theorem 25's with a fourth goal, the end of an execution's first iteration,
  which its base pass reaches without a report or after one; the plans of a base pass, of the
  step pass after it and of the path after the execution read disjoint sets of executions
  (`cvx`, `lemma_cfromk_plan`), so they combine into one. Conclusion (`ccatchk`): under theorem
  25's hypotheses, with `usable` clauses that name tags older than their loop execution, for any
  roots of that form, some instance reports at `m` (theorem 20) and, whatever pointers the paths
  reset, some path of the check reports or fails a latch check. `lemma_khead_roots`,
  `lemma_klatch_roots`: the head and the latch read the roots only at the slots filled in the
  snapshot. `theorem_kcontract_multi_dfcc_frames`: the same with the frame model.
- `watched_kbook.rs`: the exposure bookkeeping. `xbx` relates two states that are equal except
  for which tags are marked exposed (each slot's `exposed` and `cexposed` bits, `root_exposed`,
  `unknown_exposed` and `many_exposed`). Without wildcard trees and pointers created from
  integers, every step but an exposure keeps it, with the same verdict (`lemma_cnext_bx`), and
  so do the head, the latch check and the `usable` clauses. `xnext_w` is the step after the
  head of a loop with a contract: an exposure that the slots cannot follow sets `many_exposed`
  and passes, and every exposure keeps `xbx` with the state before it (`lemma_cnext_w`);
  `crun_w` and `cst_w` are the contract runs with it.
- `watched_kdfcc6m.rs`: the check's paths through several loops with exposure slots, as CBMC
  runs it (`cfrom6d`): theorem 26's, where a path that takes a head `h >= 1` of an execution
  first runs its base pass, as in theorem 28. In a base pass the steps are `xnext_w`'s, and the
  executions inside it take their heads from a second plan (`bplan`), which a path reads only at
  the executions it visits (`lemma_cfrom6d_bplan`).
- `watched_kdfcc6b.rs`: the base pass of an execution whose head the plan picks after the first
  runs over a part of the run where the path's virtual run keeps no exposure and the instance
  gives no tag created there an exposure slot (`lemma_cregion6`). There the check's state is
  related (`xbx`) to a shadow, the state of theorem 26's path that takes every exposure through
  the unknown tag (`crho_x`), which is one of theorem 26's positions (`cat6m`); every event
  keeps the relation and the verdict (`lemma_cev6b`, `lemma_cseg6b`), and so do the heads
  (`lemma_chead_bx`).
- `watched_kdfcc6r.rs`, `watched_kdfcc6t.rs`: `theorem_kcontract_multi_dfcc6` (theorem 29,
  several and nested loops, any `k`, as CBMC runs the check). A base pass's case analysis
  (`lemma_cbmain6`, `lemma_cbloop6`) is theorem 28's on the shadow: it reaches the end of the
  first iteration, or reports at a latch check or at an initialization of a tag the check does
  not know. The main recursion (`lemma_cmain6d`, `lemma_cloop6d`) is theorem 26's, with each
  base pass (`lemma_cbase6d`, which starts it from the snapshot as its own shadow) before the
  step pass. Conclusion (`ccatch6d`): under theorem 26's hypotheses, for any start, any number
  of exposure slots and any roots `rts(i)` of each loop execution, whatever pointers the paths
  reset, some path of the check as CBMC runs it reports, with the first iteration of every
  execution it enters at a later head. `theorem_kcontract_multi_dfcc6_frames`: the same with
  the frame model.
- `watched_kint.rs`, `watched_kintev.rs`, `watched_kintnb.rs`, `watched_kintst.rs`: the check
  after the head of a loop with a contract, in runs with pointers created from integers
  (`cnext_i`). Past a head the wrappers fail closed (`WATCHED_PAST_LOOP_HEAD` in
  `aliasing_watched.rs`): an exposure that the slots cannot follow sets `many_exposed`, a
  protector end runs as with `many_exposed`, and a retag into the tracked allocation through a
  pointer created from an integer, through a tag of a wildcard tree, or through the unknown tag
  while the allocation has a wildcard tree sets `lost` (`kwild_parent`). The relation `crel_i`
  between theorem 19's instance and the check is theorem 22's `crel` with codes and ancestors
  compared on the check's slots (`kmk`: `W`, `T` and the exposure slots the check holds, all
  filled before the first loop entry), the exposure slots compared where the check holds them,
  and the wildcard trees, `lost` and the number of exposure slots the instance's; the check has
  chosen `unknown_exposed`. One event (`lemma_ci_step`): if the check's verdict is `OK`, so is
  the instance's, and after the event the relation holds or the check has set `lost`.
- `watched_kinth.rs`: the heads after a loop head (`chead_i`, `lemma_chead_i`). With the
  instance's choices at the head and `unknown_exposed` chosen, the head state passes the head's
  check and is related to the instance, if the iterations the head skips hold no retag through
  a pointer created from an integer or a tag of a wildcard tree (`cnowild`). Also the base
  pass's head (`cbase_i_ok`), the `usable` clauses and the latch check (`lemma_clatch_i`).
- `watched_kintp.rs`: the check's paths as CBMC runs it (`cfrom_i`, `cent_i`): theorem 28's, with
  the plain steps before the first loop head and `cnext_i`'s after it, every head choosing
  `unknown_exposed`, base passes included, and, once the check has set `lost`, heads that keep
  the snapshot. From then on every access, deallocation, protector end of a tag the run made and
  retag that reads reports, and so does the latch check of every iteration entered before
  (`lemma_clost_step`, `lemma_clost_main`).
- `watched_kintr.rs`: `theorem_kcontract_int` (theorem 30, several and nested loops, any `k`,
  with pointers created from integers, as CBMC runs the check). Before the first loop entry the
  path is theorem 19's instance. After it the path is related to the instance or has set `lost`
  (`crl`, `lemma_cseg_i`). The case analysis (`lemma_cmain_i`, `lemma_cloop_i`,
  `lemma_cent_rel_i`) is theorem 28's with one more goal: a retag through a pointer created from
  an integer or a tag of a wildcard tree in an iteration a head would skip. The path takes that
  iteration instead, sets `lost` at the retag, and fails the iteration's latch check. A first
  initialization of a tag the check does not know goes through a tag below it, which the check
  does not know either, or through a pointer created from an integer or a tag of a wildcard
  tree; both report (`lemma_first_init_i`, `lemma_cfinit_rep`). The check's choices are the
  instance's before the first loop entry, and after it the instance's when it fills `W` or `T`,
  else none (`cchk_i`). Conclusion (`ccatch_i`): under theorem 28's hypotheses, for any start,
  any number of exposure slots, any pointers created from integers and any roots `rts(i, de,
  rc)` of the state `de` where the path enters the execution and of the roots `rc` of the
  execution around it (a loop inside another one in the same function keeps only the slots of
  the enclosing loop's `inits`), some instance reports at `m` (theorem 19) and, whatever pointers
  the paths reset after the first loop head (`crho0`: only heads reset pointers), some path of
  the check as CBMC runs it reports. `theorem_kcontract_int_frames`: the same with the frame
  model.
- `watched_kroots.rs`: the roots as the wrappers compute them, and why the base pass and the
  step pass of one loop execution use the same ones. `kroots` is the masks
  `watched_aliasing_loop_roots` and the root functions of `aliasing_watched.rs` compute from
  the roots' codes, whether each root reaches the tracked byte, and the slots' state, bounded by
  the enclosing loop's `inits`. A written root whose every use is exact (`KRoot.exact`, the
  compiler's flag) may activate only the slots above it; another may activate the descendants of
  every slot on its path, and every slot for the allocation's root tag. The check's steps keep the slots a state filled, with their
  ancestors and trees, and the trees only grow (`kroot_keep`, `lemma_cnext_i_keep`,
  `lemma_crun_i_keep`). So the masks the step pass computes in the state the base pass left
  agree with those of the snapshot on the slots it filled (`lemma_kroots_keep`), which gives the
  same head and latch check (`lemma_kroots_step_head`, from `lemma_khead_roots` and
  `lemma_klatch_roots`), when every root's code names filled slots of an existing tree
  (`kroots_ok`). It does whenever the code is the check's code of a tag the instance knows, as
  `crel_i` relates them (`lemma_ccode_root_ok`), or the unknown tag.
- `watched_kvals.rs`: the checked iteration's values, on the program's state alone. `VRun`
  gives, for each loop execution of `lx`, the program's values at each head (`at`), the
  locations each iteration writes (`all`, and `own` outside the executions inside it), and the
  loop's write set, locals and invariant as CBMC's encoding sees them; `vrun_ok` states that an
  iteration changes only what it writes. `vchecks` are the checks CBMC's encoding makes of an
  iteration: its own writes are in the write set or the loop's locals, the write set of an
  execution inside it is included in its own with its locals, the invariant holds where the
  execution starts (`STEP`) and where the iteration ends. `vhead_ok` states that the havoc at
  `STEP` can give the step pass the run's values at a head: they agree with the base pass's end
  outside the write set and the locals, and the invariant holds there. One loop
  (`lemma_vone_loop`): for an execution with none inside it, the havoc can give every head's
  values, or the first iteration whose checks do not all pass fails one on a pass the havoc can
  give (`vfail_reach`: the base pass for the first iteration, else the step pass from a head
  whose values the havoc can give). Nested loops and loops in callees (`lemma_vnested`): for all
  the run's loop executions, either each passes CBMC's checks, a path reaches its start with the
  run's values, and the havoc can give every one of its heads' values (`vexec_ok`), or one of
  CBMC's checks fails on a path that reaches it (`vfail_at`). The search follows the run
  (`lemma_vtree_from`, `lemma_vtop_from`): the executions of an iteration in their order, each
  from a start the path reaches (`vctx`: the executions before it in its place pass, and the
  iteration it is in runs from the run's values), then the iteration's own checks. An execution
  whose iterations pass, with the executions inside them, writes only in its write set and its
  locals (`lemma_vtree_frame`), since CBMC includes an inner loop's write set in the enclosing
  one's and an inner loop's locals are the enclosing loop's. `theorem_kcontract_vals` (theorem
  31, and `theorem_kcontract_vals_frames` with the frame model): under theorem 30's hypotheses,
  and for the program's values around the run's loop executions, theorem 30's conclusion holds,
  and either the havoc can give its path the run's values at every head it uses, from starts it
  reaches with the run's values, or one of CBMC's checks of the loop contracts fails on a path
  of CBMC's program. Either way Kani reports.
- `watched_kexpose.rs`: `theorem_kexposed`, the `k + 1` rule in every run: every exposed tag
  is the root, a slot's own reference or `Cell` mark of an exposed slot, or `many_exposed` is
  set.
- `watched_kwild.rs` (Part E, phase 1), in runs with pointers created from integers, against
  the tree semantics (`xtrace`: the code's run, with the code's tag of every tag the tree
  creates):
  - `theorem_kstruct` (theorem 14): on every prefix the tree accepts, for any choices, each
    filled slot holds a tag of the tree; its `anc` bits are its ancestors among the slots; its
    `tree` is its tag's tree; `tree_older` records which slots are older than each wildcard
    tree's root; every exposed tag but the root is a slot's, a `Cell` below a slot's tag
    (`cexposed`) or below the root (`root_exposed`), or `many_exposed` or `unknown_exposed` is
    set; a slot holds a `Cell` exactly when its `cell` bit is set, never in `W` or `T`; every
    tag of the tree has its code tag.
  - `theorem_kwild` (theorem 15): in such a state, if the code does not give up and the exposed
    slots outside the source tree have the tree's candidacy, `watched_wildcard`'s decision is
    the tree's (theorem 11 on the slots' tags), and each slot is local, foreign or neither as its
    tag is.
- `watched_kperm.rs` (Part E, phase 2), in the same runs, when they follow Kani's frames (A5,
  `a5_frames`):
  - `theorem_fact3`: in a run the tree accepts, of two unrelated tags of the allocation's tree,
    a protected initialized one is older than a protected unconflicted Reserved one.
  - `theorem_kperm` (theorem 16): on every prefix the tree and the code accept, for any choices,
    every slot's permission, protector and initialization are its tag's (`xprel`), except in
    three recorded ways: with `maybe_disabled`, a tag of the allocation's tree may be Disabled
    and not initialized (a skipped write end) and a tag of a wildcard tree more
    damaged (`dmg_le`); and a conflict a skipped read end gives a protected Reserved slot is
    pending until the slot's own end in the same return, never at an event that is not a
    protector end. The skipped-end flags (`since_write`, `after_write`) have their invariants.
  - `theorem_kwild_run` (theorem 17): at a wildcard access of such a prefix where the code does
    not give up, theorem 15's premise holds, so the code's decision is the tree's: candidacy
    exact or flagged.
- `watched_kalarm.rs` (Part E, phase 3): `theorem_kno_false_alarm` (theorem 18): in such runs,
  for any choices, at an event the tree accepts after verdicts that were all `WATCHED_OK`, the
  code reports `WATCHED_OK` or a fail-closed code (`kgiveup`), never undefined behavior the tree
  does not see. `lemma_write_end_ancestors`: no theorem needs an order of the protector ends of
  one return.
- `watched_kcomplete.rs` and `watched_kinst.rs` (Part E, phase 4): `theorem_kcomplete`
  (theorem 19, no missed failure): for events that follow Kani's frames, which the tree accepts
  up to the last one and rejects at the last one, some choice of the slots gives a run of the
  code that exists and reports `WATCHED_OK` before some event at or before the last, and not
  `WATCHED_OK` at it (undefined behavior or a fail-closed code). The choice: `W` at the
  violating tag, `T` at the failing end's tag or at the last protector end that changed `W`'s
  tag, the exposure slots at the first exposed tags in creation order. Its pieces: per-slot
  failures and exactness (`xexact`), the lost-tag invariant (`xukn_inv`), the slot holdings
  (`xhold_inv`, `xe_inv`), the code's bookkeeping from the events alone (`theorem_xsh`),
  feasibility at exposures (`lemma_xfeas`), the run's existence (`lemma_xbuild`) and the final
  case assembly (`lemma_xselect`, `lemma_xfinal`).
- `watched_mcomplete.rs` (with `--cfg watched_annot`): `theorem_mcomplete` (theorem 19m): for
  that choice, every run of the mask code's entry points with right hints reports the same
  (`lemma_mxtrace_view`, `lemma_xtrace_unique`); `theorem_mcomplete_noexp` (theorem 20m), the
  same for theorem 20.
- `watched_knoexp.rs`: `theorem_kcomplete_noexp` (theorem 20, `noexp`'s remainder): in runs without pointers created from integers, theorem 19 holds with `T`
  never filled at a retag of a shared reference, for any `k`, `k = 0` included. `T` is at the
  last write end that changed `W`'s tag; the read ends after it only give `W`'s tag a pending
  conflict (`lemma_read_end_change`), gone before the next event that is not a protector end
  (A5), so `W` is exact at the failing event (`lemma_xwexact_at_r`); a shared reference is
  Frozen and never Active (`lemma_fd_run`).

The `KState` spec includes, in the wildcard access, the wildcard-read rule (a read through a
wildcard tree keeps `maybe_disabled` on the slots a skipped protector end may have changed), and
a sticky `lost` flag, set by a protected reference that would start a wildcard tree past the
13th, after which accesses and protector ends give up and a loop latch fails. It has the `Cell`
rules of the exposure fix: exposure marks the exposed tag itself; an exposed `Cell` is a
wildcard candidate whatever its permission; exposure slots may hold `Cell`s (the `cell` mask),
which no access or protector end changes; exposing a `Cell` below a slot or below the root sets
that slot's `cexposed` bit or `root_exposed`.

```
verus library/kani_core/verus/watched_monitor.rs
```

Expected: `3417 verified, 0 errors`, and `3436 verified, 0 errors` with `--cfg watched_annot`,
which adds `watched_mcomplete.rs` (theorems 19m and 20m) and the mask-code links of the footprint
stub proof (both counts include that proof, described below). The sources are the ones Kani runs
(with the wildcard-read rule, the `lost` flag, the fail-closed defaults and the `Cell` rules),
so the mask code (`watched_impl_m.rs`) and the boolean `k`-slot code (`watched_impl_k.rs`), whose
per-slot functions have specifications, are verified by default.

### Footprint stubs

`watched_stub.rs` and the `watched_stub_*.rs` files prove the theorem that lets Kani rely on
`#[kani::stub_verified]` for a function with a `#[kani::footprint]`: if a program with the
function's body fails the aliasing checks, Kani reports a failure of the program with the stub.
The model is an instance of the watched-tag monitor (the slots `W` and `T` with full nodes, both
checked) that runs programs over pointer variables.

```
verus library/kani_core/verus/watched_monitor.rs                                   # 3417 verified
verus library/kani_core/verus/watched_monitor.rs --cfg watched_annot               # 3436 verified
verus library/kani_core/verus/watched_monitor.rs --cfg watched_annot --cfg fp_annot  # 3739
```

The last one runs on the sources with `footprint_monitor_annotations.patch` applied (from the
repository's root: `patch -p1 < library/kani_core/verus/footprint_monitor_annotations.patch`),
which adds the specifications of `../src/aliasing_footprint_monitor.rs`'s functions. Nothing is
assumed, admitted or `external_body`.

**The theorem** (`watched_stub.rs`):
- Part 1: the order `dom` (UB-dominance: every sequence of events that is undefined behavior from
  the old node is undefined behavior from the new one) is a simulation of local and foreign
  steps, unprotect and protector end kinds. It compares the initialized flag only under a
  protector: the transitions read it only there, and none makes an unprotected node protected
  (`lemma_unprotected_stays`), so the two states of an unprotected node are each at or below the
  other (`lemma_dom_unprotected_init`) and lead to the same verdicts. The end check Kani runs
  computes a stronger order (`dom_check`: also, a node that becomes Frozen is initialized, which
  without a protector constrains only that flag), and `dom` is the transitive order the proof
  composes.
- Part 2: the instance model and its reachable-state invariant (`cinv`), kept by every step.
- Part 3 (`lemma_sim_run`): after the call, when the stub's configuration is related to the
  body's (`rel`), a failure of the program with the body has a failure of the program with the
  stub.
- Part 4 (`lemma_w_witness`, `lemma_kani_witness`): a run that fails on `T` alone has a run
  that fails on `W` (the slots swapped, or `T`'s tag watched in `W` alone), so "some instance
  fails" is the same with both slots checked and with `W` checked, as Kani reports.
- Part 5 (`lemma_call_same`): the proof's obligation (`proof_ok`: havoc, with no slot at memory the
  body allocates; entry in assume mode, simulation, body, end check) gives the call.
- Part 6 (`theorem_stub_sound_same`): stub soundness at a placement the proof covered.
- Part 7 (`theorem_protected_sources`): where a protected argument meets another argument at a
  written byte, the program with the stub fails anyway, so the sources check counts unprotected
  sources only.

**Several stubs** (`watched_stub_multi.rs`): a harness may rely on the stubs of several calls.
`theorem_stubs_sound` replaces them in program order, each step the theorem with the stub's gate
at one call (`theorem_stub_sound_g`, `watched_stub_after_call.rs`), whose prefix holds the stubs before it
and whose rest the bodies after it: a failing run of the program with every body gives a run of
the harness with every stub that fails as Kani reports it. `theorem_stubs_sound_mcode` (with
`--cfg watched_annot`) is the same for the mask code Kani runs, with the stub flag set from the
first stub's start on (`mharness_fails`).

**Allocation extents** (`watched_stub_extent.rs`): the stub runs no body, so whether the
function's own accesses and pointer offsets stay inside its allocations is decided at the stub.
It checks that each range of the footprint lies inside its source's allocation (the proof assumes
it). Where the gate is lifted it also checks that the call's pointers into the tracked allocation are
aligned for their pointees, that the bytes they and the ranges cover lie inside the allocation,
and that every range there goes through one of them. With one such pointer, the proof's separate
call gave each pointer argument an allocation that starts at it and ends where its pointee or its
last range ends (every execution of the proof with the harness's own pointers is separate and
tight, and one of them has the caller's values, a hypothesis on the harness); with several, they
are raw pointers the generated harness makes, and those bytes, widened at both ends to their
largest alignment, fit in the harness's window, which the harness puts at either end of its
buffer. `theorem_ex_side`: a run that leaves the caller's
allocation leaves every allocation that starts no earlier, or every one that ends no later.
`theorem_ex_tight`: the separate call's allocation is such an allocation on both sides.
`theorem_ex_own`: so a proof whose executions with the harness's own pointers are all separate and
tight, one of them with the caller's values, covers the caller.
`theorem_ex_placements` and `theorem_ex_covered`: with several pointers, the harness has a
placement of each kind, aligned as the caller's pointers are and holding the footprint's ranges,
so a run that is undefined behavior at the caller is undefined behavior at one of them.
`theorem_ex_queries`: a query of Kani's memory predicates gets the caller's answer at those
placements, or reaches outside the window or the allocation at one of them, which voids the
proof. The run must not depend on its pointers' addresses beyond their residues modulo their
alignments. `theorem_ex_partition`: some placement of the generated harness (raw pointers in its
one buffer, every other pointer alone in an allocation) reproduces which of the call's pointers
share an allocation, over all allocations, exactly when at most one allocation holds two or more
of them and those are raw pointers the harness makes.

**What the body can observe** (`watched_stub_closed.rs`): the stub theorem takes the placement of
the call's pointers into the tracked allocation as the proof covered it; this model, of values
with provenance and independent of Tree Borrows, proves that the body has no other pointers into
it. A value carries the provenance of the pointers it was made from; the body's statements are
computations whose result carries some of their inputs' provenance, casts to integers (none),
loads and stores through a pointer into the allocation it names, the addresses of globals and new
allocations; the fragment's exclusions are the statements it does not have. `theorem_closed_list`:
at every point of a run, a pointer into an allocation that exists at the call derives from an
argument that points into it, from a pointer into it in memory at the call, or from its name if
it is a global. `theorem_closed_list_counted`: when no pointer into it was stored in memory since
the program started (what memory holds of it at the call is the program's initial data, which
names only globals) and no argument points into it if it is a global, the body's pointers into it
derive from the call's arguments that point into it, the ones the placement check counts; or it
is a global that no argument points into, and they derive from its name and the program's initial
data, as in every run of the proof (for a writable static, because a body whose proof passes reads
it only through a counted pointer or a `static` footprint item, which stays excluded).
`theorem_root_access_fails` (`watched_stub_root.rs`, in the stub model): a body that reaches the
tracked byte through its allocation's root, as a static's name gives it, with an access or a retag
that reads, before any other pointer with the root tag, fails its proof where the byte is not
memory the body allocated: the proof's havoc admits a caller state in which `W` holds a protected
Active node below every argument, so the body's accesses through its arguments pass and the
access through the root is undefined behavior.
`theorem_closed_list_live`: the same for what the body's variables and the memory it can reach
hold, with the premise on memory only outside allocations that nothing at the call names.
`theorem_stubs_escape` and `theorem_stubs_closed`: in a harness with several calls, Kani computes
the escape bit with stubs, whose havocs of their `modifies` targets stand for their bodies'
stores. Kani's rule at stubs: the bytes of the `modifies` targets of every stub whose call may
hold a pointer into the tracked allocation (a counted pointer of the call points into it, or it is
a global) count, summed from the harness's start, and once they can hold a pointer the bit stays
set. With that rule, and a hypothesis on such a body while the count is smaller (of the memory
that exists at its call, it writes only its `modifies` targets; fewer bytes than a pointer's carry
no provenance; its result, a typed value havoc in the stub, carries none), a call where the bit is
clear meets the premises of `theorem_closed_list_live` in the real program, so at every call, not
only the first, the body's pointers into the allocation derive from the call's counted pointers,
or from the program's own names and initial data in the global case: the bodies of the calls that
cannot hold such a pointer store none, and the others leave theirs only in their own allocations,
which nothing names after them. These are the covered placement's premise at each call of
`theorem_stubs_sound` (`call_ok_at`), whose prefix holds stubs: the stubs' value havocs can give
the bodies' values, so some run of that prefix has the real program's values at the call, and the
link between the two models is the one trusted for a single call.

**Calls inside a footprint proof** (`watched_stub_closed_m.rs`): inside a footprint proof, the
frames that are alive at a stub's call (the generated harness, the contract's closure, the frame
that dispatches to it) hold the call's arguments in their own address-taken locals, so the escape
bit is set at every such call, although the body cannot reach those locals when nothing it can
reach points into them. The model marks a set of allocations (such locals, from their storage
start or their frame's entry to their storage end or their frame's return, where their locations
end) and keeps three bits: the escape bit for a store of a pointer into the tracked allocation
outside the marked allocations, the machinery bit for one inside them, and the reach bit for a
store of a pointer into a marked allocation outside them, a conversion of one into an integer, and
a stub's call with a pointer into one among its arguments. `theorem_stubs_escape_m`: at a call
where the escape and reach bits are clear and no pointer of the call points into a marked
allocation, the premises of `theorem_closed_list_live` hold with the marked allocations among
those out of reach, so the body's pointers into the tracked allocation derive from the call's
(`theorem_stubs_closed_m`). `theorem_stubs_escape_m_outer`: where the escape and machinery bits are
clear, the conclusion of `theorem_stubs_escape` holds whatever the reach bit. `lemma_havoc_store_m`:
a store of a value that names no allocation, such as the bytes that the generated harness chooses
for its buffer, sets none of the bits.

**The code Kani runs:**
- `watched_stub_kcode.rs`: the theorem for the `k`-slot code (`theorem_stub_sound_kcode`). Each
  event of `watched_kspec.rs` (access, retag, protector end, deallocation, exposure) on a state
  with `ksinv` is the model's step on the view of `W` and `T` (`lemma_kstep_corr`; `W` and `T`
  are never `Cell` exposure slots), so a failed run of the program with the body is a failed run
  of the model, and a failure Kani reports in the model's stub program is a failed run of the
  code's stub program (`krun_stub`: the gate with its check of the arguments' tags, and exposures
  that no longer stop the run after a stub). `lemma_proof_no_expose`: a body whose proof passed
  has no exposure, `dyn` call or (outside fresh memory) deallocation at the byte.
- `watched_stub_mcode.rs` (with `--cfg watched_annot`): the theorem for the mask code Kani runs,
  for every hint the compiler gives the sites (`theorem_stub_sound_mcode`), through
  `watched_impl_m.rs`.
- `watched_stub_code.rs` (with both cfgs): the functions of `../src/aliasing_footprint_monitor.rs`
  compute transcriptions of the model. `watched_dom_slots` computes `dom_check` on every slot of
  the mask, which implies the model's end check (`lemma_fdom_slot`); `watched_fp_havoc`,
  `watched_fp_havoc_tag` and `watched_fp_violation` are a havoc that admits every reachable
  caller, its argument tags and its violation test. Where the tracked byte is read-only, the havoc's states that pass the
  proof's assumption there (no slot filled) are those whose view is the caller with no tracked
  borrow, and every such caller is one (`lemma_ro_havoc`, `lemma_ro_view`).
  `watched_fp_same_wt` and `watched_fp_tag_wt` test whether the havoc chose the harness's own
  state (`lemma_same_wt_view`, `lemma_tag_wt`). `FpAfterCall`, the flags of the harness after the call,
  is a struct changed only by `watched_fp_after_call_enter`, `_event`, `_touch`, `_alloc` and `_leave` and
  read by `_end`, `_borrow` and `_allocated`; with the tag store's epochs and fields
  (`watched_epoch_sum`, `watched_epoch_next`, `watched_tag_record`, `watched_tag_accept`) they
  give `theorem_after_call_code_decision` (the code restores only where no statement of the call may
  change a permission at the byte), `theorem_after_call_code_post` (its post mode fails where the model's
  does), `theorem_forget` (a tag stored before a forget is unknown after it) and `theorem_after_call_code`
  (whichever way the code goes, Kani reports). `theorem_tag_store` proves the tag store a memory
  with forgetting (`tstep`), and `lemma_tag_mix` that bytes of two different stores give the
  unknown tag.
- `watched_stub_head_code.rs` (with both cfgs): the footprint part of a loop head makes every
  choice of the model's head (`head_ok`). From the state where the loop starts,
  `watched_fp_loop_w` leaves `W` free or fills it, below `T` or not where `T` is filled, and never
  refills a `W` filled there (`lemma_loop_w_complete`); `watched_fp_loop_fill` gives it any
  unprotected node and leaves the other slots alone (`lemma_loop_fill_complete`), keeping the
  code's state invariant (`lemma_fill_ksinv`); `watched_fp_loop_tag` gives each carried pointer any
  pointer the head's monitor admits, plain or a slot's own reference, as a tag that meets the
  code's tag invariant (`lemma_loop_tag_complete`); together, for every monitor the model's head
  allows on top of the plain head's state (`lemma_fp_head_complete`), with inputs the functions
  accept. The plain head's function is the `k`-slot code's (`watched_kloop.rs`). Their premise,
  that where the loop starts the ancestors of `W` and of `T` are closed under ancestors
  (`mclosed`), follows from the code's invariant (`lemma_mclosed_of`), which the stub's havoc
  establishes (`lemma_havoc_kclosed`) and the head's plain part, fill and tags keep
  (`lemma_mhead_kclosed`, `lemma_fill_kclosed`, `lemma_loop_tag_kclosed`).
- `watched_stub_anc.rs`: in every state of the `k`-slot code's run the slots' ancestors are
  closed under ancestors, and so are the slots above every tag a variable holds, which are filled
  (`kanc_closed`, `ktags_closed`). A new borrow fills a slot with its parent tag's slots and itself
  (`lemma_knb_closed`), and so does a keep (`lemma_kkeep_closed`, `lemma_kkeeps_closed`); every
  other step changes no slot's ancestors (`lemma_kstep_closed`, and for runs `lemma_krun_closed`).
- `watched_stub_clause_code.rs` (with both cfgs): the code's clauses of a loop that carries
  pointers compute the model's. A carried pointer's
  `usable` (`watched_fp_usable`, with `watched_fp_own_tag`) is `Usable` with both masks set
  (`lemma_fusable`); the plain monitor's (`watched_loop_usable`) is `Usable` with `W`'s mask set
  where `W` was filled where the loop started and its check passed there (`lemma_musable`). The
  relation between two pointers' keys is `Rel` with the start's masks where both keys name slots,
  and holds otherwise (`lemma_frel`); the roots' consistency is `Consistent` for a tag of the own
  tree other than the root tag, and for any tag of it where the root is exact (its writes may
  activate only the slots above it, `Consistent`'s `ex`, as the roots have it), and implies it for
  the root tag otherwise (`lemma_fcons`). The `kani::alias`
  predicates `on_path` and `above` (`watched_fp_on_path`, `watched_fp_above`, which `fp_alias_value`
  runs for tags of the allocation's own tree at a byte their pointers describe) are the model's
  `onpath_b` and the relation on the filled slots among `W` and `T` (`lemma_fonpath`,
  `lemma_fabove`): at a latch the code's predicate passing gives the model's, `above` as `Rel` with
  `W`'s mask and `T`'s where `T` was filled at the start (`fabove_cl`, `lemma_latch_alias`), and at
  the head the model's gives the code's (`lemma_head_alias`; the head fills only `W`). The functions
  (`watched_fp_usable`, `watched_fp_loop_key`, `fp_loop_rel`, `fp_loop_consistent`) are in
  `../src/aliasing_footprint_monitor.rs`, with their specifications in the annotations patch
  (`fusable_fn`, `fkey_fn`, `frel_fn`, `fcons_fn`). They read only `W` and `T`: they mask the
  exposure slots out of the slots above the pointer, of the slots filled where the loop started
  and of the slots whose holders they count, so the lemmas hold whatever exposure slots are
  filled. That is sound: the head assumes and every latch checks the same functions, so the
  assumption and the check weaken together, and a weaker assumption keeps every state the stronger
  one kept; the check is there only to make the next head's assumption hold of the real state, and
  the model, which has `W` and `T` only, is what carries it there (`watched_stub_head_clauses.rs`);
  and no transition of `W` or `T` reads an exposure slot, whose own checks at accesses only add
  failures. The head's tag for a pointer with no slot above it is `WATCHED_TREE_TAG`, whose
  consistency clause is the model's (`lemma_head_rep`); `lemma_latch_clauses` and
  `lemma_head_clauses` give the model's clauses from the code's at a latch, where Kani's state
  corresponds to the model's (`kcorr`), and the code's from the model's at the head.

**The proof's harness** (`watched_stub_own_call.rs`, `watched_stub_after_call.rs`, `watched_stub_n.rs`):
- `theorem_harness_call` (the proof's own call: a footprint proof's harness whose prefix or
  top-level call fails makes Kani report a failure, in the prefix or in the proof's instance that
  is the harness's own state, where the entry retags and protector ends are asserted) and
  `theorem_nested` (a footprint stub inside the call of a footprint proof's target: the outer
  proof with the inner stub and its gate implies the outer obligation with the inner body).
- `theorem_after_call_tops`: a footprint proof's harness with any number of top-level calls of the target,
  every one but the last restoring, reports a failure (`tops_reports`), for every function `sef`
  the code may use for the pointer states it keeps after each restore (a function, not a
  quantifier: Verus does not unfold a recursive spec function whose recursive call is under a
  quantifier). `theorem_after_call_two_restore` is restated from it (`bad_se`, `bridge_sef`), and
  `theorem_after_call_from` and `lemma_post_call` cover a later call after a restore and in post mode.
- The post-mode rule: a top-level call after one that touched the byte or allocated its object
  fails as undecided (`rule_cut`). `theorem_post_rule_undecided` (such a harness is always
  reported) and `theorem_after_call_ruled` (every harness: a failing run is reported) cover every
  harness, and, in the annotated build, `theorem_post_rule_code` proves the rule's condition
  (`watched_fp_after_call_enter`'s result) is true exactly after a call that left post mode.

**Entry retags** (`watched_stub_entry.rs`, `watched_stub_after_call.rs`): a proof whose instances have raw
arguments unknown (tags the havoc keeps above `0xE0`) proves the footprint for every placement
(`theorem_unknown_raw`). For a retagged argument whose tag the proof keeps unknown that is false
(`theorem_unknown_ref_counterexample`), and the entry-retag rule restores it: in assume mode, a
protected entry retag from an unknown tag that does not read the byte fails as undecided
(`sstep_r`, `run_r`, `proof_ok_ur`). With the rule, a proof Kani passes proves the footprint for
every placement, whatever the arguments' entries (`theorem_unknown_ref_ruled`), and Kani fails the
counterexample's proof (`lemma_kd_ruled`). Testing the rule without its read condition gives the
same steps (`lemma_rule_reads`).

**Recursion and loops** (`watched_stub_rec.rs`, `watched_stub_head.rs`, `watched_stub_n.rs`): a
stub from any configuration a proof's instance reaches; recursion by induction on the depth of the
real execution (`theorem_rec_tree2` with two inner calls per frame, `theorem_rec_treen` with any
number, `lemma_outs_ext`, `lemma_proof_ok_outs`; with keeps, `watched_stub_rec_k.rs`: the inner
stub with its gate and keeps replaced by its body inside an instance of the outer proof,
`theorem_call_cont_k_fin` relating the two runs after the call, directly or through the view
without a `T` the body filled (`krel`), so that the outer end check and the outer keeps' checks
carry over (`theorem_nested_k`), and the induction `theorem_rec_treen_k`; with static sources,
`watched_stub_rec_r.rs`: each frame's obligation over the runs in which its root arguments hold the
root's pointer, the segment before an inner call giving the inner root arguments the root's pointer
(`pre_roots`, which `Root`s at the segment's end give, `lemma_pre_roots_seg`), `theorem_nested_r`
and the induction `theorem_rec_treen_r`, with keeps `theorem_rec_treen_k_r`); the head of a loop
that carries pointers admits
every reachable head state, with its link to Kani's latch checks (`theorem_loop_head_link`,
`theorem_loop_head_link_kept`) and the hypothesis on protector variables at a head (`lemma_head_pv_w`,
`lemma_head_pv_t`, `theorem_loop_head_link_run`, `theorem_loop_head_link_kept_run`), and with the clauses the head
assumes besides the roots relation and `known` (each carried pointer's `usable`, the plain monitor's `usable` of a
pointer the loop does not write, the relations between the slots above the loop's pointers, the roots' consistency),
carried from the latch to the head's view of the real state (`watched_stub_head_clauses.rs`:
`theorem_loop_head_link_cl`, `theorem_loop_head_link_kept_cl` and their `_run_cl` forms);
`kani::alias::on_path`, which reads every filled slot that is not Disabled and so can fail of the view where an
iteration filled `W` through a pointer whose tag Kani lost (no pointer of the view has its bit), carries to the
head's choice that leaves such a `W` out (`watched_stub_on_path.rs`: `hview`, a choice of the head because `W` was
free where the loop started, `theorem_loop_head_complete_op`; from it Kani's run follows the real one with `W` dead,
so a failure of the real iteration is one Kani reports, and `theorem_loop_head_link_op`,
`theorem_loop_head_link_kept_op` and their run forms carry the latch's conditions, the clauses and `on_path` to the
next head's choice; `theorem_loop_end_link_op`, `theorem_loop_keeps_link_op` and their kept forms run the code after
the loop from it; at the first head the choice is the view, `lemma_hview_entry`); wildcard accesses after a
head that havocked a carried tag fail closed. A footprint proof's end check after a loop with a
contract in the body (`watched_stub_loop_end.rs`): the code after the loop runs from the head's
choices, one of which is the head's view of the real state at the loop's exit
(`theorem_loop_head_complete`); where every such run passes the end check, so does the real run
(`theorem_loop_end_link`, `theorem_loop_end_link_kept`), the snapshot's slots and the simulation
being Kani's state, which the loop's havoc does not touch. The head havocs on CBMC's first pass too,
so the code after a loop that ran no iteration runs from a state that some number of iterations
reaches: a footprint of a function with such a loop must cover what the loop does for every number
of iterations (`wr(p)`, not `if n > 0 { wr(p) }`). That costs precision only; a head that keeps the
start state on the first pass would remove it and is not implemented. The keeps' checks after such a loop
(`theorem_loop_keeps_link`, `theorem_loop_keeps_link_kept`): the same transfer for `keeps_ok`,
where the code's keep check fails as unsupported for a kept pointer into the tracked object with an
unknown tag (`kept_known`: a pointer the real run keeps known is known in Kani's run); a kept
pointer the head made unknown therefore fails closed. `kani::alias` predicates in a loop's
invariant (`watched_stub_alias.rs`): each is a statement about every filled slot above a pointer
(`usable_rd`, `usable_wr`, `on_path`, `above`), so where the real state at a head meets a clause,
the head's view of it, with the real slots or those without a `T` an iteration filled, meets it or
leaves it undecided, which fails closed (`theorem_alias_head`). The latch checks a clause of
Kani's state, not of the real one; the clause theorems above carry it from there (`usable_rd`,
`usable_wr` and `above` as `usable` and the relations do, `on_path` to the head's choice
without a dead `W`).

**Read-only bytes** (`watched_stub_ro.rs`): at a tracked byte in read-only memory (a constant, a
promoted value, a literal, a static without interior mutability, or what their initial data
points to) every write and every deallocation of the program is undefined behavior whatever the
tag (`rstep`, `rrun`; the stub's replayed items are no accesses of the program and follow only the
borrow rules, `rstepf`). There the proof's caller holds no tracked borrow (`watched_fp_enter`'s
assumption after the havoc), and that stands for every caller. A real run keeps no Disabled node
and no protected Active one at such a byte (`jmon`), and from such slots no other statement fails
for the borrow rules (`lemma_jstep`): a statement fails only by writing, or on a pointer whose tag
the checks do not know. So a run's verdict depends only on which pointers are unknown, and Kani's
run, which knows no pointer the real one does not (`unk_le`), fails at the same statement or
earlier, whatever its slots hold (`lemma_rstep_le`, `lemma_rrun_le`). The proof's instance for the
caller with no slot and the same pointers known (`ro_caller`, among those `proof_ok_ro` covers:
the instances with no choice) runs the body with an empty monitor and fails only by writing or on
an unknown pointer, so the call with the body never fails for a real caller and keeps its slots
so (`theorem_ro_call`), and wherever the stub's run goes on it knows no pointer the body's does
not (`theorem_ro_after_call`). With keeps the kept pointers are known where their sources are, by
the keep check (`theorem_ro_call_k`, `theorem_ro_after_call_k`); a nested stub's proof with the
inner call's real body follows from the one with the stub (`theorem_ro_nested`), and recursion by
induction on depth (`theorem_ro_rec`, `theorem_ro_rec_call`); at a loop head the head's view, and
the one without a dead `W`, knows no pointer the real state does not (`lemma_ro_head`). The end
check is not used there: no later event at the byte can tell what the body's reads did to a
caller's node, since only a write could, and every write fails. Nor is the havoc's choice of the
harness's own state, which the assumption excludes where the harness holds a borrow at the byte:
the harness's call never fails there (`theorem_ro_call`), and its later events fail only by
writing or on unknown pointers, which Kani reports from any state.

**Keeps** (`watched_stub_keep.rs`, `watched_stub_kkeep.rs`): `returns` and `stores` of a new
borrow. The model's `Keep` statement (`watched_fp_keep`'s new borrow) has no access, gives a plain
pointer with its source's bits and, where its choice is `W` and `W` is free, fills `W` with the
declared node (`decl_ok`: unprotected, initialized, not a Cell, not a conflicted Reserved). In
post mode (`post_step`) a kept tag is known where its source is.
- `theorem_stub_sound_k` (and `_closed`): with the keeps' checks in the proof (`proof_ok_k`: the
  kept pointer known, with its source's bits on the slots filled at the snapshot; the declared
  node at or below a `W` the body filled with the kept pointer below it; at most one such kept
  pointer), a failure of the program with the body is one Kani reports of the program with the
  stub and its keeps (`lemma_keep_apply`, `lemma_tail_dt`, `lemma_tail_rel`).
- `kkeep`, the keep on the `k`-slot monitor, is the model's keep on the view, Cells included
  (`lemma_kkeep_corr`), and `theorem_stub_sound_kcode_k` is `theorem_stub_sound_k` for the
  `k`-slot code. In the annotated build, `watched_fp_keep_new` is `kkeep` on the view
  (`lemma_mkeep`), its end check `watched_fp_keep_verdict` (with `watched_fp_dom_w`) is
  `keep_ok`'s (`lemma_keep_check_code`), and `theorem_stub_sound_mcode_k` is the theorem for the
  mask code Kani runs.
- Cell keeps: `KItem.cell`; a Cell keep is its source's tag and never fills `W`.
- `same(src)` keeps (`lemma_same_src_keep`): the stub's statement is the Cell keep's (the
  source's own tag), and the proof's check that the kept pointer's tag at the return is the
  source's at the snapshot (`same_ok`) gives `keep_ok` for it, since a pointer older than a `W`
  the body filled is never below it; so `theorem_stub_sound_k` covers such a keep.
- `same(ret...)` keeps (`watched_stub_same.rs`, `theorem_stub_sound_s`): the kept pointer gets
  the tag of another keep's pointer (a new borrow, a Cell keep or a `same(src)` keep), and the
  proof checks that the body returns the two with the same tag (`same_ret_ok`). The model places
  the stub's copy right after the return, which touches neither pointer; in the program with the
  body the same copy changes nothing there, so the program with the copies inserted fails where
  the program with the body does, and `theorem_stub_sound_k` gives the failure of the program
  with the stub.
- Several kept pointers: `keeps_ok` admits any number of keeps, with at most one kept new borrow
  below a `W` the body filled in each instance of the proof; where two are below one, the stub's
  keeps are siblings and the theorem does not apply.

**`frees`** (`watched_stub_frees.rs`): footprint items are (argument, write, deallocation),
and `seg_a` replays a deallocation as `Dealloc`. `theorem_stub_sound_d` covers a proof that checks
the body's deallocations (the deallocation check at a byte a `frees` item covers) through the body
with its deallocations as writes (`dacc`). Stubs inside a proof have no `frees` item
(`no_frees`). With keeps (`watched_stub_keep_d.rs`): `theorem_stub_sound_k_d`, where the proof
checks the keeps at the return of the body with its deallocations checked (`proof_ok_k_d`); that
is the keeps' proof of the reduced body (`lemma_proof_ok_dacc_k`), and the keep theorem applies to
it. The stub's deallocation is in its replay, before its keeps, as in the code, whose release of
the saved `Box` at the stub's end runs in specification mode and makes no event. With
`same(ret...)` keeps too: `theorem_stub_sound_s_d` (`theorem_stub_sound_s` on the reduced body);
with static sources: `theorem_stub_sound_k_d_r` and `theorem_stub_sound_s_d_r` (on the reduced
body, `theorem_stub_sound_k_r` and `theorem_stub_sound_s_r`).

**Static sources** (`watched_stub_static.rs`): a `static PATH` item accesses the static's bytes
through its root tag, which the body gets by naming the static (`Stmt::Root`, the same pointer in
the model). The model passes the root's pointer as a raw argument of the call (the arguments `rs`,
`Entry::Raw`), which holds the root's pointer at the call (`havoc_root`; a `Root` right before the
call gives it, `lemma_root_arg`). `theorem_stub_sound_r` is the stub theorem with the proof's
obligation over the runs in which those arguments hold the root's pointer (`proof_ok_r`): the
proof's harness reaches the static by its name, and its havoc chooses the slots, not the root's
tag. The caller-side chain uses the obligation only at the caller's state with the argument
variables' own references dropped, and at its slot swap and projection, which keep a root pointer
the root's (`lemma_obligation_body_r`, `lemma_call_same_r`, `theorem_call_cont_r`). With keeps:
`theorem_stub_sound_k_r`, the keep theorem with the keeps' obligation over those runs
(`proof_ok_k_r`) and the root arguments the root's in every instance that reaches the call
(`call_root_all`). With `frees` items: `theorem_stub_sound_d_r`, the `frees` theorem with its
obligation over those runs (`proof_ok_d_r`). With `same(ret...)` keeps
(`watched_stub_same_r.rs`): `theorem_stub_sound_s_r`, the `same(ret...)` reduction with both
obligations over those runs (`proof_ok_k_r`, `proof_ok_s_r`), ending in `theorem_stub_sound_k_r`.

**The call sites.** Nine scripts check, on Kani's source, where the verified functions are
called and where the ungated gate's hypotheses are checked; script-based tests run them, and a
tenth checks that they catch plausible edits:
- `check_after_call_sites.py <library/kani_core/src>` (`aliasing_after_call_sites`): the calls of
  `watched_fp_after_call_*`, the post-mode rule in `watched_fp_enter`, the keeps' borrow, and the
  structure of the hooks' idle shortcut (`fp_idle`, which skips the hooks without footprints):
  the flag holds only while the footprint state has its initial value, each hook returns its
  listed answer while it holds, every field those answers depend on has its listed initial value,
  and the wrappers call the hooks only behind the flag (its rule 7);
- `check_keep_sites.py <library/kani_core/src>` (`aliasing_keep_sites`): the glue's calls of the
  keep's functions;
- `check_event_sites.py <kani root>` (`aliasing_event_sites`): from `check_aliasing.rs`'s
  lowering of actions to the library, every access, retag and deallocation action reaches a
  reviewed wrapper with its hooks (the entry-retag rule's `fp_unknown_entry_retag` among them),
  which the wrapper runs unless the footprint state is idle (`fp_idle`, rule 7 of
  `check_after_call_sites.py`), no other action or model call does, `WATCHED_MODELS` leaves no tag-table event in place, a stub's
  checks and keeps run alone (a stub that starts inside them, outside specification mode, fails
  closed), and a stub returns only after its gate and its keeps, a proof only after its end check
  (`--limits` prints what it cannot check);
- `check_global_sites.py <kani root>` (`aliasing_global_sites`): the ungated gate's check of
  globals, from the answer of `kani::mem::is_global_object` (generated after the codegen of every
  item, from every symbol of static lifetime and every function) to the gate's check at every
  stub's call where the gate may pass;
- `check_escape_sites.py <kani root>` (`aliasing_escape_sites`): the ungated gate's escape bit,
  from every store of a pointer in memory (an address-taken local is memory; every argument in
  memory at a function's entry), every storing intrinsic and every conversion of a pointer into a
  union value, to the bit, which only the harness's start clears, and to the gate's check of it;
  a null pointer, which points into no allocation, is no escape;
- `check_count_sites.py <kani root>` (`aliasing_count_sites`): the count of a stubbed call's
  pointers (the placement and extent checks), the gate's expression, the proof's separate case,
  the clause walk (`stub_clause_effects`: every statement and terminator kind listed, and as
  effects a write outside its frames, `kani::assume`, a call through a pointer, of a foreign
  function, of a function without a body, of one it cannot resolve, of a Kani hook or intrinsic
  that is not known to be free of effects, a loop with a contract, a writing Rust intrinsic, its
  limit), the harness's single start, the head of every loop with a contract, the driver's record
  (a proof that did not verify or is a `should_panic` harness, `#[kani::stub]`, and a run that
  weakens the checks keep the harness gated), and the stub's value havocs under the checks of
  values (`stub_havoc_complete`, `havoc_complete`);
- `check_total_sites.py <kani root>` (`aliasing_total_sites`): a stub's run never stops without a
  report (the models its actions lower to never assume);
- `check_item_kind_sites.py <kani root>` (`aliasing_item_kind_sites`): the sites that the stub
  theorems of static sources, `frees` items and keeps rest on: the macros' walks of the
  footprint's items, the keeps' sources, kinds, declared nodes and records, the frees' saves,
  drops and deallocations, and the static items' bindings and tags, the gate check of these
  items together with a loop with a contract, a `kani::alias` predicate or recursion (its rule
  210), and, for every stub, the calls that the checks cannot follow, which count as recursion
  (rule 211), and the inputs that hold a function pointer, which keep the stub gated (rule 212);
- `check_loop_sites.py <kani root>` (`aliasing_loop_sites`): the premises of the loop theorems
  and of `theorem_alias_head` that no proof reads: Kani's state outside the loop's havoc, the head's
  snapshot, the proof's marks outside the body's loops, one encoding of loops in proofs and in
  other runs, and the evaluation contexts, latch and tag reads of the `kani::alias` predicates;
- `site_mutants.py <kani root>` (`aliasing_site_mutants`): each of a list of plausible edits of
  the sites (a dropped case, a weakened condition, a moved statement) fails one of the scripts.

What the scripts cannot do: find a rule that no one listed (a channel no rule covers passes every
check), check that the instrumentation emits an action for every event of MIR's semantics (the
test suites and the Miri comparisons cover that), see into code a pin does not name (the clause
walk's frame analysis is pinned at its exclusions, not at every case), or tell an equivalent
rewrite from a change of meaning (a pin is text: a refactoring fails it until the pin follows, and
a change through a macro, a type or a callee that keeps the pinned text passes it).

**What Kani relies on, and what stays gated.** The ungated mode (opt-in) lifts the gate only for
a stub at a call outside the proof of another footprint, where the theorem's hypotheses hold and
the code checks them, and whose footprint the theorems cover (after this list):
- the gate's check that every argument into the tracked object has a known tag (`args_known`), and
  the placement checks (each source alone in its allocation, or a placement a proof ran);
- the fragment: no pointer created from an integer, no exposure into the tracked allocation
  before the first stub, no loop head that havocked carried tags;
- the hypotheses of what the body can observe: no pointer of the call points into a global, which
  the body could name (`check_global_sites.py`), and no pointer into the call's tracked
  allocation was stored in memory before the call, where the body could load it (the escape bit,
  `check_escape_sites.py`: unions and types the walks cannot follow count as unknown, and a stub
  whose call may hold such a pointer counts its havocked bytes);
- value havocs that can produce every output the run's checks tell apart (Kani's own `Arbitrary`
  for scalars, arrays, tuples, `Option` and `Result`, so no user code runs in the stub outside
  specification mode): a havoc of a `modifies` target only for types whose every byte pattern is a
  value (integers and floats, and arrays, slices and tuples of them, thin raw pointers), in every
  mode, since a body can leave any bytes there through a cast pointer; a result's havoc of the
  values of its type, where the proof checks the function's result at each return with Kani's
  valid-value predicate, only for result types the predicate decides exactly (other result types
  keep the stub gated), and with valid-value checks only for types whose every byte pattern is a
  value; with initialization checks, uninitialized bytes too, which no havoc produces, so no stub
  with a value havoc passes;
- values at the stub's call: every pointee the proof covered with values of its type only (behind
  a reference or a `Box`, a raw pointer that the generated harness's buffer does not cover, a
  pointer stored in an argument's pointee), every element a footprint range reaches, and every
  argument passed by value holds a value of its type, which the gate checks with the valid-value
  predicate for the types it decides exactly (the predicate holds for exactly the type's values,
  up to the address bits of pointers: a set of types the site checks pin case by case, compared
  with rustc's validity check on samples, not proved), and every other type keeps the stub gated,
  as does a value that holds a function pointer: the proof covers only the values its harness
  makes (a hypothesis on the harness), and no harness can generate a function pointer (no
  `kani::Arbitrary`), so a stub whose inputs hold one stays gated (`holds_fn_pointer`, rule 212 of
  `check_item_kind_sites.py`); the buffer covers the bytes of one generated pointee, never two at
  once; slice and `str` references have lengths of at most `isize::MAX` bytes; what stays assumed
  is that the address bits of the pointers in those values (the alignment and dereferenceability
  of references and `Box`es) are valid, as the placement theory assumes;
- the stub's run is the model's stub program: the user code it runs before its gate (clauses,
  field holders, their temporaries) runs in specification mode, and a stub that starts inside
  another stub's checks or keeps fails closed (`check_event_sites.py`, check 8); the macros reject
  control flow that leaves a clause, and the compiler fails closed at a return of a stub before
  its gate and its keeps, or of a proof before its end check (check 9); the clause code makes no
  assumption (no `kani::assume`, no hook that assumes, no loop with a contract, whose exit the
  loop-contract pass assumes), so every path through the clauses reaches the stub's statements or
  fails as a report, and a stub whose clauses may do one of these stays gated; the harness's start
  runs once per execution (a harness that the run calls as a function fails closed);
- the sources check excuses a source as protected only where its entry retag protects it: an
  argument's own value (`theorem_protected_sources`); a field or a static is unprotected;
- the extent check (`watched_stub_extent.rs`): each range of the footprint inside its source's
  allocation; the call's pointers into the tracked allocation aligned, covering with the ranges
  bytes inside it, every range there through one of them; with one pointer, every execution of
  the proof with the harness's own pointers separate and tight (each pointer argument alone in an
  allocation that starts at it and ends with its pointee or last range: the cover of one that is
  not must be unsatisfiable), and one of them with the caller's values, a hypothesis on the
  harness (`theorem_ex_own`);
  with several, raw pointers the generated harness makes, the bytes widened to their largest
  alignment fitting in its window; no memory predicate of the proof asking about memory outside
  an allocation, nor, with several pointers, past the window; at most one allocation holding two
  or more of the call's pointers, all raw pointers the harness makes (`theorem_ex_partition`);
  and the function's run not depending on its pointers' addresses beyond their residues modulo
  their alignments;
- what the body can observe (`watched_stub_closed.rs`): the placement check counts every pointer
  that the call's argument values carry, in any field, or fails closed where a type hides them;
  at the call, no pointer into the tracked allocation was stored in memory since the program
  started (the escape bit: every store into memory of a value that carries a pointer into it
  sets the bit, and so does a store of an integer of a pointer's size or more or a
  read-modify-write of an atomic; a pointer's address bits stored in narrower integers, floats or
  a slice's length set nothing, and an access through them, rebuilt as a pointer, has no tag and
  fails the proof where the proof's runs reach it, a hypothesis on the harness; a store of a value that holds a union with bytes, `MaybeUninit` among them, or of
  a type the walks cannot follow sets it as unknown; a copy of a global's initial data that holds
  a pointer into it sets it, and so does a copy out of an `extern` static, whose initial data Kani
  does not know; and the gate fails closed when it is set); if the tracked allocation
  is a global (a static, a thread-local, a promoted constant, a literal), no argument points into
  it (the static bit), and a body whose proof passes reads a writable static only through a
  counted pointer or a `static` footprint item, which the static theorems cover (below;
  `theorem_root_access_fails`, with the instrumentation giving a static's name the root tag and
  the proof's tracked allocation ranging over the statics); after the stub of a call
  whose counted pointers reach the tracked allocation, or when it is a global, the bit stays set
  once the havocked bytes of such stubs, summed, can hold a pointer, and while they cannot, such a
  body writes, of the memory that exists at its call, only its `modifies` targets (its proof's
  check), fewer bytes than a pointer's carry no provenance, and its result carries none
  (`theorem_stubs_escape`); and the run stays in the model's fragment: no
  pointer made from an integer, no foreign code or inline assembly (nor a foreign function in a
  stub's contract clauses), one thread, typed value havocs that carry no provenance, no loop with
  a contract before the stub, and new allocations that are new objects;
- a stub's contract clauses, which only Kani's run executes, change nothing and cut nothing: no
  assumption (`kani::assume`, a Kani hook or intrinsic that assumes or writes: the walk lists
  every hook and intrinsic), no write outside their own frames, no call it cannot follow, and no
  loop with a contract, whose contract assumes that the loop exits (a clause whose loop does not
  exit in some state would cut the caller's executions there); a loop without a contract that
  does not exit fails Kani's unwinding check, which the ungated mode keeps on;
- a harness starts the checks once per run: a harness that a running harness calls fails as
  unsupported at its start, which would start the checks over;
- an `extern` static, whose initial data Kani does not know, counts as pointing into every
  object.

With argument items alone, the gate rests on the stub theorem and the hypotheses above. The
ungated mode also lifts it for static sources, `frees` items and keeps, each alone or as a static
source with `frees` items or with keeps none of which is `same(ret...)`, and for functions that
run loops with contracts, whose invariants may use `kani::alias` predicates. Every other footprint
keeps its gate (the exclusion list): its function may call itself, or it, or a function it calls,
makes a call that the checks cannot follow (through a function pointer, also inside the shims of
`<fn(..) as Fn*>`, a `dyn` method or the drop of a trait object, an explicit tail call, a callee
that does not resolve, or past the scan's limit of 4096 bodies), which the search for recursion
does not see and which may call it again (rule
211 of `check_item_kind_sites.py`); it has keeps with `frees` items, or a `same(ret...)` keep with
a static source or `frees` items; or it has a static source, a `frees` item or a keep, and its
function, or a function it calls, runs a loop with a contract or evaluates a `kani::alias`
predicate. What is proved of each, and which of its obligations are hypotheses on the code, which
the site checks pin (`check_item_kind_sites.py`, `check_loop_sites.py`):
- keeps (`returns`, `stores`): proved at a caller's call for kept new borrows, at most one of them
  below a reference the body created in each instance of the proof, and for Cell, `same(src)` and
  `same(ret...)` keeps, but the glue around the verified keep functions is checked by reading
  only; two kept pointers below one reference the body created (the proof's check accepts them
  unless that reference is Reserved with interior mutability) and `Cell` members of declared
  nodes are not proved;
- `frees` (of a `Box`): proved at a caller's call, with keeps too (`theorem_stub_sound_k_d`, with
  `same(ret...)` keeps `theorem_stub_sound_s_d`, with static sources too `theorem_stub_sound_k_d_r`
  and `theorem_stub_sound_s_d_r`); the glue around the replay is checked by reading only;
- statics: proved at a caller's call as raw arguments holding the static's root
  (`theorem_stub_sound_r`, with keeps `theorem_stub_sound_k_r`, with `same(ret...)` keeps
  `theorem_stub_sound_s_r`, with `frees` items `theorem_stub_sound_d_r`); that the proof covers every value a caller can leave in a writable
  static the body reads is a hypothesis on the code: DFCC havocs every writable static at the
  harness's start, and a write, an `assume` or a branch of the harness before the call narrows
  that, so either the proof havocs those statics again at the call (every byte pattern, since a
  caller can leave bytes that are no valid value through a cast pointer, and with no stored tag)
  or the harness's code before the call touches no static;
- recursion: proved under shape conditions on the frames that Kani does not check, with keeps too
  (`theorem_rec_treen_k`, where a kept pointer the run with the inner body keeps known is known in
  the run with the inner stub), and with statics (`theorem_rec_treen_r`, with keeps
  `theorem_rec_treen_k_r`, where an inner stub's static items reach the static by its name, the
  model's `Root`s before the inner call), not with `frees` items in inner calls;
- loops with contracts in a footprint function's body: the end check and the keeps' checks after
  the loop are proved from the head's choices (`theorem_loop_end_link`, `theorem_loop_keeps_link`);
  the keep check's and the loop clauses' tests of whether a pointer is in the tracked object read
  only the pointer's object and the tracked object's id, which a run's monitor choices and the
  loop's head do not change, a hypothesis on the code: so a kept pointer into the tracked object
  whose tag is unknown fails as unsupported in every run (`kept_known`), and a clause about a
  pointer outside the tracked object, which the code takes as true, is true at a latch and at the
  next head alike for the real run's values, and needs no transfer; and the loop's havoc
  leaving Kani's state (the snapshot, the simulation, the keeps' records) as it was is a hypothesis
  on the code; evaluating the loop contract's clauses changes no state and cuts no execution: a
  function whose clauses may write outside their own locals, assume, allocate, or make a call the
  walk cannot follow fails closed at its entry, and so does every function with a loop contract in
  a crate with a harness that expects a panic, where a clause's panic would count as the expected
  one; that Kani's head produces every choice the theorems admit (`head_ok`) is a hypothesis on
  the code: its calls pass free nondeterministic values and assume only their functions' results
  and the clauses the latch checks, each after the action that makes what it reads; the head's
  functions produce every such choice (`watched_kloop.rs` for the plain head's,
  `watched_stub_head_code.rs` for the three that give a carried pointer its tag and an earlier
  iteration's `W`), with the code's invariant that the slots' ancestors are closed under
  ancestors (`watched_stub_anc.rs`); and that the head's view of
  the real state meets the clauses the head assumes is proved for the roots relation, `known`,
  the carried pointers' `usable`, the plain monitor's `usable`, the relations between the
  pointers' slots and the roots' consistency (`watched_stub_head_clauses.rs`), given that each
  pointer such a clause reads is carried or one the loop's body does not write and that the
  code's clause functions compute the model's clauses, which is proved
  (`watched_stub_clause_code.rs`: the functions read only `W` and `T`, as the head's assumption and
  the latches' checks both do); for
  `kani::alias` predicates in loop invariants, `usable_rd`, `usable_wr` and `above` carry as those
  clauses do, and `on_path` carries to the head's choice without a `W` that no pointer of the view
  reaches (`watched_stub_on_path.rs`), which the head can make (it may leave free a `W` that was
  free where the loop started, `watched_stub_head_code.rs`); the code's `on_path` and `above`
  compute the model's on `W` and `T` (`watched_stub_clause_code.rs`); that every latch checks the
  clauses and an undecided one fails is a hypothesis on the code. At a read-only tracked byte: that
  every write and every deallocation of the program fails whatever the tags (`read_only_write`
  after both monitors' access and deallocation wrappers, and the instrumentation's assertion of
  `ACCESS_READ_ONLY` after every access that writes and every deallocation, where every access
  that needs writable memory counts as a write: an atomic other than a load or a fence, a failing
  compare-exchange included, a copy's destination, a byte fill, a volatile, unaligned or
  nontemporal store, and both places of a swap), that the flag is the
  tracked object's being read-only (`mem::is_read_only_object`: rustc's immutable allocations
  without thread-locals), and that the stub's replayed items follow only the borrow rules, are
  hypotheses on the code.

## What is proved

The abstract state (`AbsState`) is the set of trees of tags at the tracked location: the
allocation's tree, rooted at tag 0, and the wildcard trees that references created from pointers
with exposed provenance start. Each tag has its ancestors, a Tree Borrows permission (Reserved,
possibly conflicted or interior-mutable; Active; Frozen; Disabled), and whether it is protected
(strongly or weakly), initialized at the location (Miri's "accessed"), exposed, or a shared
reference to the bytes of an `UnsafeCell` (Miri's `Cell`, which acts through `alias`).
`abstraction` maps the monitor's bit sets to it; `monitor_wf` is the invariant every function
preserves.

The transitions are Miri's `perms.rs` (`local_step` / `foreign_step`, with `ProtectedDisabled`).
Every access goes through one function, `monitor_apply`, proved to apply `local_step` to the tags
of its local set, `foreign_step` to those of its foreign set, and nothing to the others, with
undefined behavior exactly when one of these transitions is. The other functions are proved to
compute the sets that Miri's rules give.

| Function | Theorem (ensures) | Plan stage |
|---|---|---|
| `monitor_new` | the fields of a fresh state (`initial_fields`), which `lemma_initial_fields` shows well formed and `initial_spec` | 0 |
| `monitor_initialize` | one root tag, Active and initialized (`initial_spec`); its body also proves that it tracks the byte it is given (`initial_tracking`, see below) | 0 |
| `monitor_covers` | `covers_spec`: the access's bytes contain the tracked byte, in integer arithmetic | 0 |
| `monitor_new_borrow` | `retag_spec`: a child of `parent`, or the root of a wildcard tree, with Miri's `NewPermission` (inside and outside the range; protected references are never interior-mutable) | 0, 1, 7, 8, 9, 11 |
| `monitor_apply` | `apply_refines`: the transitions of an access, given its local and foreign tags; `ACCESS_WRITE_FROZEN` only for a write | 2-7, 9 |
| `monitor_access` | `access_refines`: the access through a tag; from a wildcard tree, also Miri's wildcard access to the other trees; `ACCESS_WRITE_FROZEN` only for a write | 2-7, 9, 11 |
| `monitor_wildcard_access` | `wildcard_refines`: Miri's `perform_wildcard_access` on every tree (`wild_access`); `ACCESS_WRITE_FROZEN` only for a write | 11 |
| `monitor_dealloc` | `dealloc_refines`: a write through the pointer, then `ProtectedDealloc` for strong protectors | 10 |
| `monitor_end_protector` | `end_protector_refines`: Miri's `perform_protector_end_access`, skipping the wildcard trees that may hang below the tag (`min_exposed_child`) | 9 |
| `monitor_expose` | `expose_spec`: the pointer's own tag becomes exposed, a `Cell`'s too (Miri's `expose_tag`) | 11 |
| `monitor_store` | `store_spec`: the tag of a pointer stored in memory is recorded, so that the frame that created it keeps it | 11 |
| `monitor_return` | `return_spec`: protectors end; unexposed tags of the frame that are not returned are dropped | 9 |
| `monitor_loop_head` | `loop_head_spec`; when its result is true the state is well formed (`lemma_loop_head_wf`) | loops |

All of them also preserve `monitor_wf`.

## The tracked byte and the wildcard settle guard

The abstraction is about one location and does not contain it, so the theorems above say
nothing about which byte is tracked. `monitor_covers` has a contract (`covers_spec`: range
membership of the tracked byte), and so has `monitor_new` (`initial_fields`). `monitor_initialize`
proves in its body that it records the object and offset it is given and clears
`exposed_values` (`initial_tracking`). Its theorem is unchanged, so callers cannot use that
fact. A theorem that states it would be a change to the frozen specification.

`monitor_access` and `monitor_wildcard_access` prove in their bodies that a wildcard access is
decided only when the candidates outside the source tree did not change (`wild_settled`, which
`lemma_settle` shows is the test `monitor_wildcard_settle` makes), and that they return
`ACCESS_UNKNOWN_WILDCARD` only when the candidates did change. `wild_access` computes the
access from the candidates before it, while Miri updates them as it visits the tree, so the
monitor must not decide the other case. These are assertions about the state, not
postconditions. They protect the guard, but do not constrain the returned code.

Which undefined behavior code an access returns: `apply_refines` allows any of
`ACCESS_INVALIDATED`, `ACCESS_WRITE_FROZEN` and `ACCESS_PROTECTOR`, and the compiler checks
`ACCESS_WRITE_FROZEN` only after writes (`insert_access_checks` in `check_aliasing.rs`), so a
read that returned it would go unreported. `monitor_apply`, `monitor_access` and
`monitor_wildcard_access` also ensure that a read never returns `ACCESS_WRITE_FROZEN`, and so do
the watched-tag monitor's functions whose results the instrumentation checks after an access
(`watched_apply`, `watched_wildcard`, `watched_access`, `watched_access_hint` and
`watched_loop_usable` of the mask code, which the footprint replay calls too, and the same
functions of the other two versions). Which of the other two codes an undefined behavior returns
is not fixed; the compiler checks both after every access.

## Loops with contracts

At the head of a loop with a contract, `monitor_loop_head` replaces the state with any state in
`loop_rel` with the state where the loop started. The tags alive at loop entry keep their
ancestors, protector and cell; their permissions only move down (Reserved, Active, Frozen,
Disabled); and the loop's roots, the ancestors of every tag it accesses through, only see local
accesses. The proof that this is sound has three parts:

1. Every operation keeps `loop_rel` without roots (`lemma_loop_apply`, `lemma_loop_access`,
   `lemma_loop_wildcard`, `lemma_loop_dealloc`, `lemma_loop_end_protector`,
   `lemma_loop_new_borrow`, `lemma_loop_expose`, `lemma_loop_store`, `lemma_loop_return`), from
   the operations' theorems above, if the functions called in the loop return in it. What the
   head assumes from the loop's roots, writers, `actives` and `inits` (the tags an access of
   the loop at the tracked byte may be local to: only those of the protected tags may become
   initialized at the head) is decided where each iteration ends: `monitor_loop_latch`,
   `monitor_loop_valid`, `monitor_loop_reserved` and `monitor_loop_init` decide
   `loop_latch_ok`, `loop_valid_ok`, `loop_reserved_ok` and `loop_init_ok`, and
   `lemma_loop_latch` adds the roots to the relation. So the compiler's account of what the loop accesses only affects
   precision: an iteration that breaks one of these assumptions fails as undecided.
2. Dropping the tags created by earlier iterations keeps the state well formed and the other
   tags unchanged (`lemma_project`).
3. For every well-formed state in the relation, some choice of the nondeterministic values makes
   `monitor_loop_head` produce it, up to the abstraction, and accept it
   (`lemma_loop_head_complete`, `lemma_loop_head_sound`), with the choices the head takes from
   the masks above (`lemma_loop_head_sound_inits`).

So the havoc covers every state the loop can reach at its head, without the tags of earlier
iterations. Results the checks cannot decide
(`ACCESS_UNKNOWN_*`) carry no theorem beyond `monitor_wf`; the library reports them as
unsupported.

## Mutation check

A mutation check measures what the theorems protect. It applies one-line changes (mutants) to
the executable code of `kani_aliasing_monitor!` (never to a `verus_spec` clause, a proof block
or this crate): flipped bit operations, dropped mask terms, swapped `is_write`, skipped
protector and initialized checks, changed comparisons, early or different results. Then it runs
Verus on each mutant. The runner is a separate script,
outside the repository. It was run before `monitor_covers` and `monitor_new` had contracts. Of
210 mutants covering every function of the monitor, Verus
0.2026.10.04 rejects 188 when it verifies only the mutated function, and 22 survive. Verifying
the whole crate with 2 solver threads gives the same verdict for all 188 rejected mutants and
for 20 survivors. For the other two, every full run (1, 2 and 3 threads, and for one of them
also Verus's default) ended with only a resource-limit error, so their full-crate outcome is
unknown. These verdicts hold for the configurations run. The gate's thread count (Verus's
default) was used for the unmutated proof and for some planted survivors, not for the whole
catalogue. Seven survivors are equivalent to the original. The other 15 show what
the theorems leave to the instrumentation and to tests:

- `monitor_covers` and `monitor_new` had no contract then, and a monitor whose `monitor_covers`
  is always false passed Verus: the access and deallocation wrappers in `aliasing.rs` then
  return `ACCESS_OK` before they reach the monitor, so those Tree Borrows checks were bypassed.
  Their contracts since (`covers_spec`, the exact range test, and `initial_fields`) rule that
  mutant out. `monitor_initialize`'s contract still does not state the tracked byte or
  `exposed_values`.
- The theorems did not fix which code an undefined behavior returns. `apply_refines` accepts
  `ACCESS_WRITE_FROZEN` for a read, and the compiler checks that code only after writes
  (`insert_access_checks` in `check_aliasing.rs`). A monitor that reported a read through a
  Disabled tag, or a foreign read of a protected Active tag, with that code passed Verus, and by
  the check insertion code Kani would not report the read. The postcondition that a read never
  returns `ACCESS_WRITE_FROZEN` now rejects both mutants (`monitor_apply` fails it). In the mask
  code, the same mutants of the code and of its transcription were already rejected, by the
  lemmas that tie its results to the `k`-slot code's (`lemma_mapply_code`, `lemma_musable`), and
  the new postconditions reject them too.
- No theorem uses `monitor_wildcard_settle`, and its contract restates its code. When an
  otherwise successful wildcard access changes the candidate masks outside the source tree, the
  monitor returns `ACCESS_UNKNOWN_WILDCARD`, which fails as unsupported. A monitor without that
  guard passed Verus and returns the decided result instead. Whether Miri disagrees with
  such a result on some program is not established.
- `ACCESS_UNKNOWN_WILDCARD` may follow any successful access from a wildcard tree. This is
  sound, because the result fails as unsupported, but the theorems do not prove completeness.

## What is not proved (trusted)

- That the specification (`local_step`, `foreign_step`, `retag_node`, `wild_access`, ...) states
  Miri's Tree Borrows correctly. It is a transcription of Miri's code, cited in the comments, and
  is checked against Miri by running Miri's own borrow tests under both tools. The first version
  of this specification had four rules wrong, which only that comparison found.
- The wrappers in `aliasing.rs` (pointer to object/offset, coverage of the tracked byte,
  `UnsafeCell` byte masks, passing tags across calls) and the compiler instrumentation in
  `kani-compiler/src/kani_middle/transform/check_aliasing.rs`.
- The hooks' idle shortcut (`fp_idle` in `aliasing_footprint.rs`): that the flag holds only while
  the footprint state has its initial value, and that each hook's early return is what its body
  computes from that state. Rule 7 of `check_after_call_sites.py` checks the structure this rests
  on (the accessors, the fields the hooks read and their initial values, the wrappers' test); the
  answers themselves are checked by reading, not proved.
- The tracked byte: `monitor_initialize`'s theorem does not state which byte it tracks (its body
  proves that it records the object and offset it is given, `initial_tracking`, but callers
  cannot use that), and nothing proves that the wrappers pass the right object and offset.
  `monitor_new`'s state is meant never to be used: `aliasing_initialize` must run first, at
  harness entry. `EXPOSED_TAG` must reach the
  monitor only after `monitor_note_exposed`.
- That the instrumentation checks every code an undefined behavior can return after the access
  that returns it: `ACCESS_INVALIDATED` and `ACCESS_PROTECTOR` (any of which the theorems allow
  for any access) after every access, and `ACCESS_WRITE_FROZEN` (which the monitors return only
  for a write, proved above) after writes; and that the wrappers pass the monitor the same
  `is_write` as the check uses (in `aliasing.rs`, `aliasing_watched.rs` and the footprint
  replay, a deallocation is a write, and the other accesses pass the access's own flag).
- That a wildcard access the monitor decides has Miri's result. The theorems compare it with
  `wild_access`, which computes every tag's relatedness from the candidates before the access,
  while Miri updates the candidates as it traverses a tree. The monitor returns
  `ACCESS_UNKNOWN_WILDCARD` when an otherwise successful access changes the candidates outside
  the source tree. No theorem states that guard, and nothing proves that the accesses it lets
  through agree with Miri.
- That dropping the tags created by earlier iterations of a loop is sound: it relies on the
  instrumentation giving the pointers the loop assigns the unknown tag at the head, and on
  forgetting the shadow tags the loop may overwrite, so that no later access acts through them.
  That the head forgets the shadow tags of every object the havoc may change: the objects of the
  loop's write roots, its `loop_modifies` targets and the named globals it writes, or every
  stored tag when the roots cannot name them. This is trusted, not checked at the latch.
- That `exposed_values` and the tracked byte don't change during a loop except `exposed_values`
  becoming true (`lemma_loop_head_sound` assumes it; the operations' theorems are about the
  abstraction, which doesn't contain these fields).
- That the checks where an iteration ends run, with the masks the head used, wherever an
  iteration of a loop with a contract ends (`check_aliasing.rs`; another edge back to the head
  fails as unsupported). The compiler's roots (`loop_roots` in `check_aliasing.rs`,
  `aliasing_loop_root_tag` in `aliasing.rs`) are not trusted: in both monitors those checks
  decide what the head assumes from them (part 1, and `theorem_khead_cover`, which holds for
  any masks). For the tag table, part 1's lemmas and the latch lemmas are composed in comments,
  not in one theorem.
- That dropping the tags of a returning function is sound: it relies on the instrumentation
  recording, with `monitor_store`, every tag it stores in shadow memory, and giving the other
  pointers read from memory the unknown tag.
- That Kani's events follow its frames (`frames_ok` in `watched_kframes.rs`): calls nest; only
  three kinds of retag protect, the only retags with `is_protected` in `check_aliasing.rs`: the
  entry retags of a function's reference and `Box` arguments (`entry_retags`); the caller's
  protections of the places a call passes in place, its `move` arguments and its destination
  (`in_place_protections`); and the caller's retags, at its own type, of the references and
  `Box`es in an argument that the callee declares at another type, or in any argument of a call
  through a function pointer for a parameter of the pointer's type (`caller_type_retags`), whose
  tags the callee's entry retags then
  take as parents. The caller's protections start the call's frame: the caller performs them
  right before the call, and the callee's entry code runs next, before its other instrumented
  instructions. A protector ends only where a call returns: the callee's `Return` terminator
  ends the protectors of `protector_tags` (one per entry retag) right before the return, and
  the caller then ends its own protectors, before the call's destination is written. No
  order of the ends of one return is assumed. For the tag table, the end of a caller's
  protector (`aliasing_end_in_place_protector` in `aliasing.rs`) is the end access of
  `aliasing_end_protector`, after which the wrapper clears the tag's `protected`, `strong` and
  `conflicted` bits itself, since the callee's `monitor_return` clears only the returning
  frame's tags: that clearing is a trusted step. A5 (`a5_frames` in `watched_wild.rs`: after a
  protector end, every tag created later and still protected has its own end before the next
  event that is not a protector end) follows from it; Part E's theorems 16 to 31 assume
  `a5_frames`, and their `_frames` versions the frame model.
- That Kani's check of a loop with a contract runs the paths of theorems 22 to 30. CBMC checks
  such a loop by running its first iteration from the state where the loop starts, and then the
  checked iteration from the havocked state; the code after the loop is reached from the
  latter. Both start from the slot choices made before the loop, and the theorems' paths leave
  the first iteration out. The head resets the slots to the snapshot's, so the exposure slots
  that the first iteration filled or exposed are free or unexposed again at the head. Stopping a
  run at an exposure its slots cannot follow could then stop every run that reaches a later
  violation, so after the head of a loop with a contract the wrappers mark such a run instead
  (`watched_aliasing_expose` and `WATCHED_PAST_LOOP_HEAD` in `aliasing_watched.rs`: it sets
  `many_exposed`, so every later wildcard access is undecided) and no exposure stops the first
  iteration or a later one. Without exposure slots (`k = 0`, which Kani uses when no pointer is
  created from an integer) no exposure ever stops a run. Theorems 27 (one loop) and 28 (several
  and nested loops) include the first iteration without exposure slots, theorem 29 (several and
  nested loops) with them, and theorem 30 with pointers created from integers: every base pass
  reports or reaches its step pass. What remains
  assumed: that the havoc can give the checked iteration the run's values at the head it stands
  for (the invariant holds at every head of the run, and the write set holds what the loop
  writes). Theorem 31 (`watched_kvals.rs`) proves it from the model below, for every loop
  execution of the run, nested ones and those in callees included: the havoc can give every
  head's values, from a start a path reaches with the run's values, or a check of CBMC's
  encoding fails on a path that reaches it (`lemma_vnested`), which is a report too. What it
  leaves trusted is that a path through heads whose values the havoc can give, from starts it
  reaches with the run's values, runs the run's events there: theorem 30's paths, with the
  check's choices, and the path to a failing check of CBMC's are then paths of CBMC's program.
- That the wrappers compute a loop's roots as `kroots` says (`watched_kroots.rs`, a
  transcription of `watched_aliasing_loop_roots` and the root functions in
  `aliasing_watched.rs`), that a root's tag local holds the check's code of its tag or the
  unknown tag, and that the havoc at `STEP` leaves Kani's own state (the monitor's statics, the
  roots' tag locals) and the roots' pointers as the base pass left them. CBMC's write set holds
  only targets that the loop's function names, and the monitor's statics appear only in the
  `__VERIFIER_kani_*` functions, which CBMC neither instruments nor checks; the roots are pointers
  the loop does not write (a write set that still holds one, through a struct whose field the
  loop writes, is the checked iteration's question above). From these, theorem 30's roots
  `rts(i, de, rc)` are the code's: the base pass computes them in the snapshot, and the step
  pass's, in the state the base pass left, give the same head and latch check
  (`lemma_kroots_step_head`). Theorems 23, 26 and 29 take the roots fixed for each execution
  and theorem 28 a function of the snapshot alone, which a loop inside another one no longer
  is; theorem 30 covers their runs.
- That `watched_kvals.rs`'s model is CBMC's and the program's. CBMC's encoding of a loop
  contract makes the checks `vchecks` states and havocs only the write set, which its locals
  join as the loop declares them. The invariant is a predicate on the program's values at the
  head, and on those where the execution started for what `on_entry` names; evaluating it
  changes no program value. From the same values outside the loop's locals, an iteration
  does what the run's did (Kani's code generation keeps the program's semantics, and the
  instrumentation never changes the program's values). A loop's locals are dead at its heads:
  they are the variables the loop declares, each written before it is read; a value the loop
  carries across iterations is in a variable set before the loop, which codegen declares at
  the function's entry and the write set holds
  (`tests/expected/loop-contract/loop_carried_local_havocked.rs`). Loops do not allocate: the
  write set CBMC makes for a loop never allows allocation, so a loop with a contract that
  allocates never verifies (`tests/expected/loop-contract/loop_contract_allocation_fails.rs`).
  Kani's state is outside the havoc (the previous item). A head is a visit of the loop's head,
  as for `lx`: a loop that exits by a `break` does so in code after its last head, which `lx`
  counts after the execution with the loops it runs, and where CBMC checks no invariant; CBMC
  checks those loops' write sets and writes against the exiting loop's write set, which is
  included in the enclosing one's or fails that inclusion's check. A loop in a function called
  inside an iteration is inside that iteration: CBMC passes the loop's write set to the call
  (`tests/expected/loop-contract/loop_modifies_callee_loop_inclusion.rs`). A failed assertion
  does not stop a path of CBMC's program; Kani's own checks assume what they assert, so a path
  the model takes stops early only after one of them reports.
- That a loop's heads are in one frame's own code (`fheads`): the start block has no
  predecessor, a return block is in no loop, and a loop's blocks are one function's. L2 and L4
  follow from it and the frame model. Theorems 25 and 26 cover several and nested loops,
  without and with exposure slots, and theorems 28, 29 and 30 as CBMC runs the check.
- That `lx` lists every loop execution of the run, with its place (theorems 25, 26, 28, 29 and
  30),
  as `ls` lists a loop's heads in theorems 22, 23 and 27.
- That the compiler's `may_wild` hint is set at every site whose pointer may be one created from
  an integer (theorem 19m assumes it: `mx_hints_ok`). A wrong hint at an access or a
  deallocation fails closed, but at a retag it drops the new tag without a verdict.
- That a run of the mask code exists for theorem 19m's choice: its entry points are total
  functions without preconditions, and its exposures pass exactly when the `k`-slot run's do.
- Verus, its Z3 back end, and the arithmetic semantics they assume for the monitor's `u64`/`u8`
  operations, which Kani executes through CBMC.
