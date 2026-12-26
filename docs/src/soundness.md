# Soundness

This page documents Kani's soundness guarantees and known limitations.

## What Kani Checks

Kani automatically checks for the following classes of issues:

### Enabled by default
These checks are on by default but can be individually disabled with `--no-XXX-checks` flags.

- **Arithmetic overflow**: Addition, subtraction, multiplication, division,
  remainder, shift, and negation on integer types.
- **Division by zero**: Integer and floating-point division and remainder.
- **Pointer dereference validity**: Null pointers, dangling pointers, pointers
  to deallocated or dead objects, out-of-bounds pointers, misaligned pointers.
- **Array bounds**: Index out of bounds on arrays and slices.
- **Panics**: `assert!`, `unwrap()`, `expect()`, `panic!()`, `unreachable!()`,
  and any other panic path in the code under verification.
- **Shift distance**: Negative shift amounts and shifts exceeding the bit width.
- **Float-to-integer conversion**: Non-finite float values (NaN, infinity)
  are rejected before conversion to integer types.
- **Memory leaks**: Dynamically allocated memory that is never freed (within
  the verification scope).

### Opt-in (unstable)
- **Valid value invariants** (`-Z valid-value-checks`): Checks that values meet
  their type's validity requirements (e.g., `bool` is 0 or 1, `char` is a valid
  Unicode scalar value, enum discriminants are in range). Writing bytes that are
  invalid for a type (with `write_bytes`, a copy, or through a pointer to a type
  without validity requirements) is not reported by itself; reading them as that
  type is. Like `-Z uninit-checks`, this tracks one byte chosen
  nondeterministically per harness. This is an unstable feature that may change.
- **Uninitialized memory** (`-Z uninit-checks`): Checks that memory is
  initialized before being read through pointers. This is an unstable feature
  that may change.
- **Pointer aliasing violations** (`-Z aliasing-checks`): Checks memory accesses
  against Rust's aliasing rules as Tree Borrows defines them, the aliasing model
  that Miri implements (`-Zmiri-tree-borrows`). This covers reads, writes and
  deallocations through references, `Box`es and raw pointers, the creation of
  references, the protection of references passed to a function, and accesses
  through pointers created from integers. Programs that only Stacked Borrows
  rejects pass. Like `-Z uninit-checks`, this tracks one byte chosen
  nondeterministically per harness. Where the checks cannot decide an access,
  they report an inconclusive failure ("cannot check"), never a success. A call
  that a function contract replaces is checked only with a footprint contract
  (`-Z aliasing-footprints`), and a harness that relies on footprint stubs is
  reported as GATED, a failed verification, unless the opt-in
  `-Z aliasing-footprints-ungated` lets it verify where the proof of footprint
  stubs covers the call. That mode rests on two premises that Kani does not
  check: in the default mode, that the references and `Box`es in the values
  that the stubs' gate checks are aligned and point to memory they may access;
  and that Kani's valid-value predicate describes exactly the values of the
  types that the gate checks with it (a list pinned by tests, not proved; a
  harness that involves another type stays GATED). See
  [Aliasing Checks](./reference/experimental/aliasing-checks.md). This is an
  unstable feature that may change.

## What Kani Does NOT Check

The following classes of undefined behavior are **not detected** by Kani:

- **Data races**: Kani verifies sequential code only. Concurrent programs are
  not supported.
- **Pointer aliasing violations** (Stacked Borrows / Tree Borrows): By default,
  Kani does not track reference lifetimes or enforce Rust's aliasing rules. If
  aliasing violations cause a memory safety or assertion failure, Kani will
  detect the symptom but not the root cause. The unstable `-Z aliasing-checks`
  flag detects them under Tree Borrows (see above).
- **Mutation of immutable data**: As with aliasing, detected only if it causes
  an observable failure, unless `-Z aliasing-checks` is enabled: it reports a
  write through a pointer derived from a shared reference, outside an
  `UnsafeCell`.
- **Incorrect use of inline assembly**: Kani does not support inline assembly.
  Global assembly (`global_asm!`) is ignored with a warning.
- **ABI violations**: Kani relies on `rustc` for ABI checking.
- **Formatting code in the print macros**: `print!`, `println!`, `eprint!`
  and `eprintln!` do not run the `Display` and `Debug` implementations of their
  arguments, so undefined behavior or a panic inside those implementations is
  not detected unless the unstable `-Z print-formatting` flag is enabled. See
  [Formatting in the print macros](./overrides.md#formatting-in-the-print-macros).
- **Transmute to invalid values**: `kani::any()` always produces valid values,
  but `transmute` of invalid bit patterns is not detected unless the unstable
  `-Z valid-value-checks` flag is enabled.

## Soundness Caveats

### CBMC backend
Kani uses [CBMC](https://github.com/diffblue/cbmc) as its verification backend.
CBMC is a mature tool but, like any complex software, may contain bugs. Kani
pins a specific CBMC version and runs CBMC's regression suite as part of its CI.

### Bounded verification
Kani performs bounded model checking. Loops are unwound up to a configurable
bound (`--default-unwind`). If the bound is insufficient, Kani emits an
unwinding assertion failure. Verification results are sound only if all
unwinding assertions pass. With `--no-unwinding-checks`, Kani does not check
them: the executions that the bound cuts are dropped without a failure, so
contracts, loop contracts and the proofs of footprint contracts are then checked
only up to the bound (CBMC warns `Use --unwinding-assertions to obtain sound
verification results`). In the ungated mode of footprint contracts
(`-Z aliasing-footprints-ungated`), such a run keeps every harness that relies
on footprint stubs GATED.

### Enum validity in the standard library
Kani relies on rustc's UB checks for the validity of enum discriminants, which
rustc inserts only in crates whose dependencies have a `#[panic_handler]`. core
and alloc have none, and Kani's library builds std with debug assertions off,
which turns these checks off. So Kani does not check enum validity inside the
standard library's own code. This is a known limit.

### Alignment of raw-pointer accesses
Kani checks that a read or write through a raw pointer is aligned for the
pointer's pointee type, in every crate, the standard library's code included.
These are known limits:
- Kani does not check the alignment of the pointer that an atomic intrinsic
  (`core::intrinsics::atomic_*`) takes. `AtomicU32::from_ptr` and the other
  `from_ptr` functions of the atomic types are checked: they create a reference.
- Kani does not check the alignment that `ptr::swap_nonoverlapping` requires.
- In Kani's default mode, rustc's MIR optimizations delete some accesses
  before Kani's check sees the MIR: a read whose value is unused, and a read
  or write of a zero-sized value. rustc's own check, which runs before the
  optimizations, covers them when UB checks are on (`-Z ub-checks`, which debug
  assertions turn on). Without UB checks, as in the standard library or with
  `--prove-safety-only`, they are not checked.
- A contract replacement writes an arbitrary value to each `modifies` target
  with an aligned write. A target behind a misaligned pointer fails that check
  even when the function itself writes it with `write_unaligned`. This one is
  a false alarm, not a missed error.

### Floating-point arithmetic
CBMC's floating-point reasoning uses bit-precise IEEE 754 semantics for the SAT
backend. Results are sound for standard floating-point operations. However, some
platform-specific floating-point behavior (e.g., x87 extended precision) may
differ from the verification model.

### Object size limits
CBMC represents pointers with a fixed number of object bits (default: 16,
configurable via `--cbmc-args --object-bits N`). Programs that allocate more
objects than `2^N` may exhibit incorrect wrapping behavior. This is a known
limitation tracked in [#1150](https://github.com/model-checking/kani/issues/1150).

### Function pointers
By default, unresolved function pointers are modeled as nondeterministic calls
to any function with a compatible signature. This is sound but may be imprecise
(reporting spurious failures). An unstable `--restrict-vtable` flag limits
dispatch targets based on vtable analysis, but **this is a known soundness
issue**: the analysis may exclude valid targets, causing Kani to miss real
failures (false negatives). See
[#802](https://github.com/model-checking/kani/issues/802) for details.

### Models of standard library functions
Kani replaces a few standard library functions with its own implementations
(models) when it compiles a harness. Verification results then hold for the
models, so each model is an assumption that it behaves like the function it
replaces. The models live in `library/kani_core/src/models.rs`.

| Function | Model | Assumption |
|---|---|---|
| `core::fmt::Formatter::debug_struct_fields_finish` | `debug_struct_fields_finish` | Produces the same output as the standard library: the derive passes the struct name and field names as one string separated by spaces (`"Point x y"`), or only the name for a tuple struct (`"Pair"`), and the model formats them with the same `debug_struct` / `debug_tuple` builders. |
| `core::fmt::Formatter::debug_c_like_enum_write_str` | `debug_c_like_enum_write_str` | Writes the same variant name: the space-separated word of `names` that starts at `start_index`. |

These are the helpers that `#[derive(Debug)]` calls. The standard library
looks up the names with `memchr`, whose word-at-a-time loop makes verifying any
derived `Debug` orders of magnitude slower in CBMC; the models scan the same
string byte by byte. The models rely on `derive(Debug)` passing names that
match the number of fields (a mismatch panics, as in the standard library) and
on names never containing spaces, which holds for Rust identifiers.
A harness that stubs one of these helpers (`#[kani::stub]`) uses its stub, not the model.

## Reporting Soundness Issues

If you believe Kani has failed to detect a genuine issue (false negative),
please file a bug report with the `[F] Soundness` label at the
[soundness issues tracker](https://github.com/model-checking/kani/issues?q=label%3A%22%5BF%5D+Soundness%22).
