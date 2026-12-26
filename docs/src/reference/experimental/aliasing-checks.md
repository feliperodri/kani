# Aliasing checks

`-Z aliasing-checks` checks memory accesses against Rust's aliasing rules as
[Tree Borrows](https://research.ralfj.de/papers/2025-pldi-tree-borrows.pdf) defines them, the
aliasing model that Miri implements (`-Zmiri-tree-borrows`). A harness that verifies with the
checks has no execution that breaks these rules (in the opt-in ungated mode of footprint
contracts, under two premises that Kani does not check: see
[Footprint contracts](#footprint-contracts)). Where the checks cannot follow a pointer, they
report a failure, never a success.

```rust
#[kani::proof]
fn check() {
    let mut x = 0;
    let p = &mut x as *mut i32;
    let r = unsafe { &mut *p };
    unsafe { *p = 1 }; // The write through `p` invalidates `r`...
    *r = 2;            // ...so writing through `r` is undefined behavior.
}
```

```
Failed Checks: Undefined Behavior: memory accessed through a reference or pointer whose borrow was invalidated by a conflicting access (aliasing checks)
```

The checks can be combined with `-Z uninit-checks` and `-Z valid-value-checks`, and they work with
loop contracts and function contracts (see [Contracts](#contracts)). A call that a function
contract replaces can be checked only if the function also has a footprint contract, which lists
its accesses through its pointer arguments (see [Footprint contracts](#footprint-contracts)).

## The model

Every reference the program creates gets a *tag*, a child of the tag of the pointer it is created
from. A local variable or the contents of a `Box` is reached through the *root* tag of its
allocation. Raw pointers keep the tag of the pointer they are derived from. An access through a
tag is *local* to that tag and its ancestors, and *foreign* to every other tag.

Each tag has a Tree Borrows permission: *Reserved* (a mutable reference that was not written yet),
*Active* (written through it or through a descendant), *Frozen* (a shared reference, or an active
tag after a foreign read) or *Disabled*. The rules, for each byte:

1. Creating a reference reads the memory it points to through the parent's tag, except the bytes
   of an `UnsafeCell` behind a shared reference.
2. An access through a Disabled tag, and a write through a Frozen tag, are undefined behavior.
3. A foreign write disables a tag; a foreign read freezes an Active tag. A Reserved tag survives
   foreign reads (it becomes *conflicted* if it is protected).
4. The bytes of an `UnsafeCell` behind a shared reference are not frozen: the reference acts like
   the pointer it was created from, but has a tag of its own, which exposing it exposes (rule 7).
   A mutable reference to them is not disabled by foreign writes until it is written.
5. When a function starts, every reference and `Box` in its arguments, inside structs and tuples
   too, is retagged and *protected* until the function returns: strongly for references, weakly
   for `Box`es. While a tag is protected, at the bytes it covers or was accessed through, a
   foreign write is undefined behavior, and so are a foreign read once it is Active and a write
   through it once it is conflicted. When the function returns, the end of each protector is an
   access through the protected tag (a write if it is Active, a read otherwise). A call also
   protects each place that it passes to the callee in place, a `move` argument in memory and the
   place the result is written to: the place gets a new tag with a strong protector until the
   call returns, so any other access to it while the call runs is undefined behavior. Calling a
   `Box<dyn FnOnce()>` passes the closure's environment this way.
6. Deallocating memory is a write through the deallocating pointer, and deallocating memory that
   a strongly protected argument points to is undefined behavior.
7. A pointer created from an integer (`ptr::with_exposed_provenance`) may act as any pointer into
   the same allocation whose provenance was exposed (`expose_provenance`). An access through it is
   undefined behavior if no exposed tag of that allocation allows it; an exposed shared reference
   to the bytes of an `UnsafeCell` allows any access. A reference created from such a pointer
   starts a tree of its own, and an access through that tree must be able to come from an exposed
   tag older than the reference that started it. The end of a protector skips the trees started
   after the oldest exposed tag at or below the protected one, since they may hang below it.

Tags are created where Miri creates them: when a reference is created, at function entry (rule 5),
and for every reference and `Box` in a value that Miri validates under its default retag mode:
copies with a retag, aggregates, repeats, transmutes, unsizing and subtyping casts, typed swaps,
the result of `black_box`, and the value a function returns. Only a `Box` with the global
allocator is retagged; the pointer of any other `Box` is treated like a raw pointer. Where Miri
also retags a call's arguments at the caller's type, because the callee may declare another type
(a closure called through `FnMut::call_mut`, and every call through a function pointer), the
caller first retags them at its own type, protected for the call (for a variadic function, only
its fixed parameters). The result of a call through a function pointer is retagged at the caller's
type too.

When a pointer is stored in memory, its tag is stored with it, and it is read back when the pointer
is loaded. A copy by a memory intrinsic (`copy`, `copy_nonoverlapping`) and `realloc` keep the
tags of the pointers in the bytes they copy, in the first 8 words where the source and the
destination both start at a word. Other writes forget the tags of the memory they write. Writes
that the checks cannot see forget stored tags too: a call of a C function forgets every stored tag,
and the head of a loop with a contract, where CBMC changes what the loop may write, forgets the tags
stored in the objects that the loop's writes go through, in its `loop_modifies` targets, in the
globals that its callees may write and in the locals in memory that it changes. Where the checks
cannot name those objects (in a harness with stubs, for example, or where the loop's calls may
allocate), the head forgets every stored tag. The pointers in the initial value of a static, a
constant or a promoted value have the root tag of the allocation they point to, as in Miri. Where
that allocation is read-only (the memory of a constant, a promoted value or a literal, or of a
static without interior mutability that is not a thread-local), a write to it or a deallocation of
it is undefined behavior whatever the pointer's tag, and so is an atomic load of it whose ordering
is not `Relaxed` or that is wider than a pointer, which the checks report, as Miri does.

As with `-Z uninit-checks`, Kani tracks the state of one byte of memory per harness. The byte is
chosen nondeterministically, so if any byte is accessed against the rules, some execution tracks
that byte and the check fails. The trace shows that execution.

For that byte, the checks follow a few tags in *slots* instead of keeping every tag. The
*watched* slot holds the tag whose violations are reported. The *protected* slot holds a
protected reference argument: the end of its protector is an access whose kind depends on its
own permission (rule 5). The *exposure slots*, three by default, hold the tags whose provenance
the program exposes (rule 7). The tags that fill the slots are chosen nondeterministically too,
so if any tag breaks the rules, some execution watches it. Every other pointer is known by the
slots it descends from, so the checks do not limit how many references a program creates.

Programs that only Stacked Borrows rejects pass. Tree Borrows accepts some programs Stacked Borrows
rejects, for example a mutable reference that is read through a foreign pointer before it is
written.

## Results

Each kind of violation has its own message, ending with "(aliasing checks)": an access through an
invalidated reference or pointer, a write through a pointer with only read permission, an access
that breaks the protector of a reference argument of a running function or of a place passed to
it in place, deallocating memory that such an argument points to, an access through a pointer
created from an integer that no exposed pointer allows, a write to read-only memory, a deallocation
of read-only memory, and an atomic load of read-only memory that needs writable memory.

The checks follow one byte and the references whose permissions decide its accesses, a choice that
CBMC makes in every way, each a run of the checks. After a run's first failed aliasing check, that
run reports no more undefined behavior: the proof that the reports are right covers only that first
one. Other runs, which follow other references, still report later violations on the same path.
Without footprints, the run's later "cannot check" results are dropped too; with footprints they are
reported as before. Footprint gate checks, a harness's GATED status and the check of an atomic load
from read-only memory, which depends on that memory alone, do not change. A report computed under an
over-approximation ends with a sentence that starts with "This report may be a false alarm" and
names it: after the head of a loop with a contract (the head stands for the iterations by a summary
of the states they may reach), at an item of a footprint that a stub replays in place of the
function's accesses (the report names the item and the function), after such a stub (from the state
it summarized), or in the proof of a footprint (from the state of any caller the footprint allows).
A footprint may describe more accesses than its function makes. That proof covers only reports
without that sentence: for those, the execution violates Tree Borrows at the reported access or
before it. A labeled report still fails the harness; to tell whether it is real, check the code
without the over-approximation, for example with the loop unwound, or run it under Miri. The
tag-table monitor (`KANI_ALIASING_MONITOR=table`) neither drops nor labels reports.

When the checks cannot decide an access, they fail with a message that starts with "Kani's
aliasing checks" and says what they could not follow, most often:

```
Failed Checks: Kani's aliasing checks do not know which reference this pointer was derived from, so they cannot check this access
```

This result is inconclusive, not a proof of undefined behavior. It is reported as a failure, and
the execution stops there, so a successful verification never depends on an access the checks
skipped.

## Contracts

**Loop contracts.** A loop with a contract is checked for every iteration, not only up to an
unwinding bound. At the loop's head, the borrow state may be any state that the iterations can
reach: every tag keeps its ancestors and its protector, and its permission may only have moved
forward (along Reserved, Active, Frozen and Disabled). What the loop does narrows this: the borrows
that every access of the loop goes through keep their permission, which lets a loop write through
a reborrow of `&mut x` and the code after the loop use `x`. Where each iteration ends, the checks
check that the iteration kept the state that the head assumed, and fail as unsupported if it did
not. Without footprint contracts, the tags of the references that earlier iterations created are
not kept: using one is inconclusive, never unchecked. The invariant is a specification, which the
program does not run: reading through a reference in it does not change the borrow state.

The program never evaluates a loop contract's clauses. So a function with a loop whose contract
has a clause that may write memory, assume, allocate, or call a function outside Rust or without a
body (the invariant, or the code of a `loop_modifies`, `loop_decreases`, `on_entry` or `prev`
clause) fails as unsupported where it starts, whether or not the loop runs. So does every function
with a loop contract where a panic ends an execution without a failure, so that a clause's panic
would cut the executions that reach the loop: in a harness that expects a panic
(`kani::should_panic`), where the panic would count as the expected one; in the check of a contract
that permits a panic (`panics_if`, `panics_only_if`); and with `--prove-safety-only`, which turns a
panic into an assumption. Kani compiles the harnesses that expect or permit a panic apart from the
others, so the rule does not reach a harness that does neither.

**Function contracts.** A `proof_for_contract` harness is checked like any harness, and its
`requires` and `ensures` clauses run as specifications. A call that a contract replaces
(`stub_verified`, and the inner calls of a recursive function under `proof_for_contract`) fails as
unsupported, also inside a contract clause, unless the function has a footprint contract: a
function contract describes the values that a function reads and writes, not its Tree Borrows
events.

## Footprint contracts

A footprint contract (`-Z aliasing-footprints`, with `-Z function-contracts` and `-Z stubbing`)
lists the accesses that a function makes through its pointer arguments, in order, so that a call
that the function's contract replaces can be checked:

```rust
#[kani::footprint(wr(r), rd(p))]
#[kani::modifies(r)]
unsafe fn write_then_read(r: &mut u8, p: *const u8) -> u8 {
    *r = 1;
    unsafe { *p }
}
```

The items are:
- `rd(src)` and `wr(src)`, a read or a write through a source: an argument, a pointer field of one
  (`arg.field`), or a static (`static PATH`, accessed through its allocation's root). The access
  covers the whole pointee, elements `src[lo..hi]` of it, or bytes `src.bytes[lo..hi]`;
- `if cond { .. } else { .. }`. Conditions and ranges are evaluated once, when the function
  starts;
- `frees(b)`, the deallocation of the pointee of the `Box` argument `b`, whose allocator must be
  the global one;
- `returns(..)` and `stores((*arg).field = ..)`, a pointer that the function returns or stores at
  a `modifies` target: a new mutable or shared borrow from a source (`keep_mut(src)`,
  `keep_shr(src)`, with `as Perm` for its permission), the source's own pointer (`same(src)`), or
  the pointer of another `returns` item (`same(ret.path)`). A stub cannot create references, so a
  kept result is a raw pointer.

**The proof.** A `proof_for_contract` harness checks the body against the footprint for every
borrow state of the caller at once. At the call, the borrow state becomes that of any caller that
the footprint's accesses allow. In read-only memory, where every write and every deallocation is
undefined behavior and every read is allowed, the references a caller holds make no difference, so
there the proof starts from a caller that holds none: a body may read a constant, a literal or an
immutable static that no footprint item names. A stub's replay of a footprint applies no rule of
read-only memory, since a footprint may declare a write that the function never makes. The body
then runs with every check, and where it returns, every
reference that existed at the call must have at least the permissions that the footprint's
accesses leave it, and every kept pointer the tag that its item declares. The proof fails if no
execution of its harness runs this check. The proof evaluates the footprint's clauses, which the
program never does: its conditions and ranges (those of `where` clauses too), the boxes of `frees`
items and a `Deref` through which a source reaches its field before the body, and a `Deref` through
which a kept pointer's field is reached after it, and what the fallback bodies of Rust intrinsics
run for it. So it fails as unsupported where that code may write memory, assume, allocate, or call
a function outside Rust or without a body, and, in a harness that expects a panic or with
`--prove-safety-only`, where it may panic, also in the check of a contract that permits a panic.
Otherwise, in the check of a contract that permits a panic, a panic in that code is a failure,
never the permitted panic.
With `#[kani::pointer_harness(N)]`, Kani generates the
proof's pointer arguments: each raw pointer and reference argument is either the harness's own or
any place in a window of `N` bytes, at the start or at the end of one buffer with arbitrary
contents, so that the proof covers every relative placement of those arguments within `N` bytes.

**The stub.** `stub_verified` replaces the body by a replay of the footprint's accesses against
the caller's borrow state, between the function's own entry retags and protector ends, and gives
the kept pointers their tags. So the caller's undefined behavior at the call, or later through its
arguments or the kept pointers, is reported. Each range of the footprint must lie inside the
allocation that its source points into, as the function's own access must. A call where the
footprint writes memory that two unprotected pointer arguments reach fails as unsupported, unless
a generated pointer harness whose window covers the call proves the footprint. A harness in which
an execution reaches a stub's call and none returns from it fails: the checks after the call would
hold vacuously.

**GATED.** By default, each stub adds a check of its own class that fails, since footprint stubs
are not proved sound for every footprint. A harness whose only failed checks are these is reported
as GATED, which is still a failed verification:

```
** GATED: the only failed checks are footprint gate checks: the harness relies on footprint stubs of the aliasing checks, which are not proved sound yet.
```

So by default a harness that relies on a footprint stub never verifies: it is GATED, or it fails
with the undefined behavior that the stub's replay finds.

**The ungated mode.** With `-Z aliasing-footprints-ungated` as well, the gate's check passes where
the Verus proof of footprint stubs covers the call, so that a harness that relies on footprint
stubs can be VERIFIED. Pass the option to Kani: a crate that the compiler built in this mode
through its own arguments (from `RUSTFLAGS`, for example) is rejected. With `write_then_read`
above, this proof and its caller both verify in the ungated mode, and without it the caller is
GATED:

```rust
#[kani::proof_for_contract(write_then_read)]
#[kani::pointer_harness(2)]
fn check_write_then_read() {
    let mut a: u8 = kani::any();
    let b: u8 = kani::any();
    unsafe { write_then_read(&mut a, &b) };
}

#[kani::proof]
#[kani::stub_verified(write_then_read)]
fn caller() {
    let mut x = 0u8;
    let y = 7u8;
    let _ = unsafe { write_then_read(&mut x, &y) };
}
```

The gate passes only where all of these hold, and otherwise the harness stays GATED, with a
message that names the reason:
- **The footprint** has reads and writes through arguments, their fields and statics, with
  conditions, and may free its `Box` arguments (`frees`) and keep pointers (`returns`, `stores`).
  Of the footprints that combine static sources, `frees` items and keeps, only two kinds pass: a
  static source with `frees` items, and a static source with keeps none of which is
  `same(ret...)`. Every other combination keeps the gate closed, and so does a proof with an
  execution that keeps two or more new borrows (`keep_mut`, `keep_shr`) below one reference that
  the function created. A function that may call itself keeps the gate closed, whatever its
  footprint, and so does one that, or a function it calls, makes a call that the checks cannot
  follow, such as one through a function pointer or `dyn` (see Recursion below). A function that
  runs a loop with a contract, whose invariant may use `kani::alias` predicates, can pass the gate
  (see Loops below) if its footprint has no static source, `frees` item or keep. A stub whose
  footprint has one stays GATED where its function, or a function it calls, runs a loop with a
  contract or evaluates a `kani::alias` predicate.
- **The proofs:** every proof that the harness relies on verified in the same run (Kani runs them
  first), and none is a `should_panic` harness. For the instantiation that each stub replaces, one
  of them is a generated pointer harness that returned from a call with each pointer argument
  alone at the start of an allocation that ends where its pointee or the footprint's last range in
  it ends, and every execution of it with the harness's own pointers had them so. Where the call's
  pointers share an allocation, they must fit in the window of a generated proof that returned at
  every placement of its pointers in the window. A memory predicate of the proof that asks about
  memory outside an allocation voids the proof, and one that asks about memory past the window
  voids it for pointers that share an allocation. The run must keep every check: an option that
  turns checks off, assumes panics away (`--prove-safety-only`) or drops executions (such as
  `--no-unwinding-checks`, which checks the proofs only up to the unwinding bound), an unstable
  feature or a CBMC argument that Kani does not know to keep every check, and `#[kani::stub]` in the
  harness keep it GATED, with a message that names the option. So does a harness that expects a
  panic or checks a contract that permits one, where a panic in a stub's clauses would stand for one
  of the program's, and a crate whose compiler ran with Kani compiler options other than those Kani
  passed it, from `RUSTFLAGS` or cargo's configuration (the compiler records every one it parsed),
  or read an environment variable that can change the code it builds (the compiler records every one
  it read that was set, such as `KANI_ALIASING_MONITOR`; `KANI_LOG`, `CACHE_STATS`,
  `KANI_REACH_DEBUG` and `GLIBC_TUNABLES` only change what it logs or prints). A build that cargo
  reuses keeps the settings of the run that made it, until `--force-build`. Kani rejects these rustc
  settings in the compilation of every crate, dependencies included, with an error that names the
  setting: in the ungated mode, unless `--prove-safety-only`, which keeps every stub GATED, rustc's
  UB checks turned off (`-C debug-assertions=off`, `-Z ub-checks=no`, an optimization level above 0,
  or a cargo profile's `debug-assertions = false`) and custom MIR, on which rustc runs none of its
  passes: a crate that enables `#![feature(custom_mir)]`, and any function that the harnesses reach
  and that contains custom MIR, written (`#[custom_mir]`) or inlined into it
  (`#[rustc_force_inline]`), whatever crate it comes from; in the ungated mode and in any run with
  aliasing checks, `-Z mir-opt-bisect-limit`, `-Z mir-enable-passes` entries that Kani does not add,
  and `-Z inline-mir=yes`. Kani does not check other rustc options, such as `--cfg`. Kani does not
  check enum validity inside the standard library's own code, in this mode as in any other: rustc
  inserts that check only in crates whose dependencies have a `#[panic_handler]`, which core and
  alloc do not, and Kani's library builds std with debug assertions off. This is a known limit: a
  footprint stub lifts over such code only where the inlined body would verify as well. Kani checks
  the alignment of the reads and writes through raw pointers itself, the standard library's
  included, with the limits that [Soundness](../../soundness.md#alignment-of-raw-pointer-accesses)
  lists.
- **Placement:** the check counts every pointer that the call's arguments carry, in any field (a
  null pointer, which points into no allocation, does not count), and a type that can hide a
  pointer, such as a union, keeps the gate closed. The pointers into the tracked allocation have
  tags that the checks know, are aligned for their pointees, and are placed as the
  proof covered them: one pointer in each allocation, or, in at most one allocation, raw pointers
  that fit in the generated harness's window. Every range of the footprint there goes through one
  of them.
- **What the body can observe:** no pointer into an allocation that exists at the call was stored
  in memory since the harness started, where the body could load it, and no pointer of the call
  points into a global (a static, a thread-local, a constant or a literal), which the body could
  name. Stores of integers of a pointer's size or more, read-modify-writes of atomics, copies of a
  global's initial data that holds a pointer, stores of values that hold a union or whose pointers
  the checks cannot list, and the `modifies` targets that earlier stubs havoc, once they can hold a
  pointer, count as stores.
- **Values:** the stub's inputs (the pointees of its references and `Box`es, of its raw pointers
  outside the window, and of the pointers stored in them), the elements that its ranges reach and
  its arguments passed by value hold values of their types, and its slice references' lengths fit
  in `isize::MAX` bytes. None of these values holds a function pointer: no harness can generate
  one, so no proof covers the function pointers that a caller passes, and a stub whose inputs hold
  one stays GATED. The proof checks the function's results the same way. The stub's value
  havocs must produce every value that the run's checks tell apart: Kani's own `kani::Arbitrary`
  of scalars, arrays, tuples, `Option` and `Result` for a result, and a type whose every byte
  pattern is a value for a `modifies` target, and for a result too with `-Z valid-value-checks`.
  With `-Z uninit-checks`, no stub passes.
- **What the proof's theorem covers:** no pointer created from an integer, no exposure into the
  tracked allocation before the first stub, no head of a loop with a contract before the call, no
  call inside the proof of another footprint, no harness that expects a panic compiled with the
  harness, and contract clauses without effects (no assumption other than the stub's
  postcondition, no write outside their own frames, no call through a pointer or of a function
  outside Rust or without a body, and no loop with a contract). An `extern` static counts as
  pointing into every allocation.

In the ungated mode, a pointer created from an integer after a stub fails as unsupported. The mode
also rests on two premises that Kani does not check:
- In the default mode, the stubs assume that the program's runs have no validity error that the
  gate cannot see: every reference and `Box` inside the values that the gate checks is aligned and
  points to memory it may access, which the valid-value predicate does not check. The default
  checks do not check it either.
- The gate's check of values covers only the types whose values the valid-value predicate
  describes exactly: `bool`, `char`, integers, floats, thin pointers, `NonZero`, `NonNull`, and
  arrays, tuples, closures, structs and enums of these whose tags the predicate checks exactly (an
  enum with a gap between its discriminants, for example, is not one). That list is not proved:
  scripts that the tests run pin it against Kani's source, case by case. A harness whose stubs
  involve another type stays GATED.

**Recursion.** Kani detects recursion itself, also through other functions and closures. The
proof of a recursive function's footprint checks one call of the body, with the footprint's stub
at the inner calls, so it is reported as GATED in both modes, and so is a harness that relies on
the function's stub. The proof of a recursive function that keeps or frees pointers fails as
unsupported, and so does an inner call of another instance of a generic function. In the ungated
mode, a footprint whose function, or a function it calls, makes a call that the checks cannot
follow keeps its stub GATED, since such a call may reach the function again: a call through a
function pointer (also inside the `Fn*` shims of a function pointer type), a call of a `dyn`
method or the drop of a trait object, an explicit tail call, a call whose callee does not
resolve, and any call of a function whose calls reach more than 4096 functions, where the checks
stop following them.

**Loops.** With footprints, a loop with a contract gives each pointer that it carries from one
iteration to the next any tag that the loop's head allows, instead of the unknown tag. Where the
loop starts and where each iteration ends, each carried pointer must have a tag the head can
choose, every borrow above it must allow the accesses that the program may make through it, it
must be derived from every borrow that the head assumes only the loop's own accesses reach, and
the relations between the loop's pointers must still hold; otherwise the check fails as
unsupported. With a `loop_modifies` clause, the head forgets only the tags stored in the clause's
targets and in the locals in memory that the loop assigns, unless the loop's callees may allocate.
In the ungated mode, a loop that carries pointers fails as unsupported after a footprint stub.

**Predicates for loop invariants.** With footprints and `-Z loop-contracts`, `kani::alias`
describes the borrow state in a loop invariant: `usable_rd(&r)` and `usable_wr(&r)` (every watched
borrow that `r` is derived from allows a read, a write), `on_path(&r)` (every watched borrow that
is not disabled is one that `r` is derived from), `above(&p, &q)` (every watched borrow that `p`
is derived from is one that `q` is derived from), and `known(&r)` (the checks know which borrow `r`
comes from), for variables that hold a reference, a `Box` or a raw pointer:

```rust
#[kani::loop_invariant(i <= n && kani::alias::usable_wr(&r))]
```

The checks check each predicate that the invariant evaluates as a clause of its own, where the
loop starts and where each iteration ends, and assume it at the head (`known` excepted). The
predicates themselves evaluate to true, so an invariant that negates one, or joins one with `||`,
can fail although it holds. Elsewhere, a predicate fails as unsupported, and a quantifier whose
predicate reaches one is a compile error.

**What fails as unsupported.** In a proof: calls through function pointers or `dyn`, drops of
trait objects, exposures, deallocating memory that existed at the call and that no `frees` item
names, keeping a pointer into memory that the function allocated, and the proof's check at a call
other than the harness's own call of the function. In a proof or after a stub: accesses through
pointers created from integers. At a stub: an instantiation of a generic function that no harness
proves. A proof run without `-Z aliasing-footprints`, and an automatic harness of a function with a
footprint, fail closed at their start.

## Limitations

The checks give up (the inconclusive failure above) on:

- pointers whose origin they lose: pointers copied as bytes (byte by byte, through integers, by
  `memcpy`, by a copy intrinsic past its first 8 words or between words that do not line up, or as
  bytes by a count that the copying function does not know), stored by atomic operations, written
  to a `static mut`, held by a union with more than one field that has bytes, or transmuted inside a
  value that holds several pointers;
- pointers passed to or returned by a call through a function pointer to a shim (for example a
  `#[track_caller]` function, or a closure whose arguments hold pointers deeper than the tracked
  paths), or through a transmuted function pointer whose type differs from the function's signature
  in more than lifetimes, `unsafe` and pointer types (a reference, raw pointer or `Box` may stand
  for another one whose pointee has the same kind of metadata);
- shared references whose `UnsafeCell` bytes they cannot locate: a trait object whose vtable Kani
  did not build (one in a constant's memory), a value that ends in a trait object after other
  fields with bytes or inside an `UnsafeCell`, an `UnsafeCell` whose trailing padding depends on
  the length of the slice at its tail, or cells that form more than 64 ranges in the referent;
- accesses to `UnsafeCell` bytes through a shared reference created from a pointer created from an
  integer;
- references and `Box`es they cannot retag: more than 8 levels deep in a value, after its first 16
  pointers, inside a slice or trait object passed by value, or past the first 8 pointers in the
  arguments of a call or in its returned value;
- accesses through pointers created from integers into an allocation that has more exposed
  pointers than there are exposure slots (three; `KANI_ALIASING_EXPOSE_SLOTS` sets up to four);
- references created from integers past the 13 trees (rule 7) that the checks follow per
  allocation, and the protector of such a reference;
- accesses through pointers created from integers whose result depends on the order in which Tree
  Borrows visits the exposed pointers;
- calls to foreign functions other than the C functions CBMC models (`memcpy`, `memmove`,
  `memset`, `memcmp`, `bcmp`, `strlen`) and Rust's allocator, and the SIMD gather, scatter and
  masked load and store intrinsics;
- calls that a function contract replaces (`stub_verified`, and the inner calls of a recursive
  function under `proof_for_contract`), also inside contract clauses, unless the function has a
  footprint contract;
- a loop with a contract whose iteration does not keep the state the loop head assumes, a function
  whose loop contract's clauses may have effects, and a function with a loop contract where a panic
  ends an execution without a failure (see [Contracts](#contracts)). With footprints
  (`-Z aliasing-footprints`), the first includes a loop that carries a reference or raw pointer
  from one iteration to the next (a pointer variable the loop assigns) and accesses memory through
  it that an older reference still covers, such as the reference the carried pointer was derived
  from before the loop. At the head, the checks relate the carried pointer only to the tags in the
  watched and protected slots; in an execution that follows the older reference in an exposure
  slot (any tag can be followed there, and a shared reference to a `Cell` only there), the head
  may give the carried pointer a tag that does not descend from it, and the iteration's access
  through the carried pointer then changes the older reference's permission. The checks report
  `an iteration changed the permission of a reference or pointer that the state at the loop head
  assumed only the loop's own accesses reach` instead of a result, even for a program without
  undefined behavior;
- a harness that the running harness calls as a function: the checks' state is set up once per
  execution, where the harness starts.

Code that can only panic (a standard library function that never returns, other than `exit` and
`abort`, and the functions it calls if every path through them ends in a panic) runs without the
checks. The execution fails at the panic anyway, so this cannot turn a failure into a success.
The shortcut is off with `should_panic`, `--prove-safety-only`, `panics_if`, `panics_only_if` and
stubs.

`-Z aliasing-checks` compiles the user's crates with `-Zmir-opt-level=0`, since MIR optimizations
remove copies and reborrows that create tags.

## Validation

The tests in `tests/expected/aliasing` are litmus tests, each also run under Miri with
`-Zmiri-tree-borrows` and with Stacked Borrows; their names say what Miri reports, except for the
test that the `README.md` there lists. The tests of footprint contracts are in
`tests/expected/aliasing-contracts`. The monitor that follows the slots is proved against Tree
Borrows' rules, as transcribed from Miri, with Verus (`library/kani_core/verus`). The same proof
shows that if a program with a function's body fails the aliasing checks, Kani reports a failure of
the program with the function's footprint stub, at a call whose placement the footprint's proof
covered.
