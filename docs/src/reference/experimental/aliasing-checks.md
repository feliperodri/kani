# Aliasing checks

`-Z aliasing-checks` checks memory accesses against Rust's aliasing rules as
[Tree Borrows](https://research.ralfj.de/papers/2025-pldi-tree-borrows.pdf) defines them, the
aliasing model that Miri implements (`-Zmiri-tree-borrows`). A harness that verifies with the
checks has no execution that breaks these rules. Where the checks cannot follow a pointer, they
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
loop contracts and function contracts (see [Limitations](#limitations)).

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
   access through the protected tag (a write if it is Active, a read otherwise).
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
allocator is retagged; the pointer of any other `Box` is treated like a raw pointer.

When a pointer is stored in memory, its tag is stored with it, and it is read back when the pointer
is loaded. Other writes forget the tags of the memory they write, and so do the memory intrinsics,
which copy bytes without their tags; writes the checks cannot see, by C functions and by a loop
contract's havoc, forget every stored tag.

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
invalidated reference or pointer, a write through a pointer with only read permission, a write
that breaks the protector of a reference argument, deallocating memory that such an argument
points to, and an access through a pointer created from an integer that no exposed pointer allows.

When the checks cannot decide an access, they fail with a message that starts with "Kani's
aliasing checks" and says what they could not follow, most often:

```
Failed Checks: Kani's aliasing checks do not know which reference this pointer was derived from, so they cannot check this access
```

This result is inconclusive, not a proof of undefined behavior. It is reported as a failure, and
the execution stops there, so a successful verification never depends on an access the checks
skipped.

## Limitations

The checks give up (the inconclusive failure above) on:

- pointers whose origin they lose: pointers copied as bytes (byte by byte, through integers, by
  `memcpy` or by a copy intrinsic of more than one element), stored by atomic operations, written
  to a `static mut`, or transmuted inside a value that holds several pointers;
- pointers passed to or returned by a call through a function pointer to a shim (for example a
  closure coerced to a function pointer, or a `#[track_caller]` function), or through a
  transmuted function pointer whose type differs from the function's signature in more than
  lifetimes, `unsafe` and pointer types (a reference, raw pointer or `Box` may stand for another
  one whose pointee has the same kind of metadata);
- shared references whose `UnsafeCell` bytes they cannot locate: an unsized referent such as
  `&dyn Trait` or `&[Cell<T>]`, a single-variant enum that contains a cell, or a cell past the
  first 64 bytes of the referent;
- references and `Box`es they cannot retag: more than 8 levels deep in a value, after its first 16
  pointers, inside a slice or trait object passed by value, or past the first 8 pointers in the
  arguments of a call (4 in its returned value);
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
  function under `proof_for_contract`), outside contract clauses;
- a loop with a contract whose iteration does not keep the state the loop head assumes.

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
test that the `README.md` there lists. The monitor that follows the slots is proved against Tree
Borrows' rules, as transcribed from Miri, with Verus (`library/kani_core/verus`).
