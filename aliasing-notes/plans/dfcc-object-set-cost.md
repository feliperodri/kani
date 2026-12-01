# Why a `modifies` contract harness on `mem::swap` takes 8 GB

Reproducer: `s.rs` (`ptr_swap_assert`), Kani `kani-vvc`, `-Z function-contracts`, default `--object-bits 16`.

| CBMC options | time | peak RSS | SAT vars / clauses |
|---|---|---|---|
| Kani default (object bits 16) | 31 s | 8.1 GB | 12.7 M / 42 M |
| `--object-bits 12` | 5.6 s | 0.53 GB | |
| `--object-bits 8` | 0.5 s | 0.06 GB | |
| `--arrays-uf-always` (object bits 16) | 1.1 s | 0.50 GB | 4.2 M / 10 k |

Cause:
- DFCC's write sets keep `allocated` as an object set indexed by object id
  (`__CPROVER_contracts_obj_set_create_indexed_by_object_id`, `cprover_contracts.c`): an array of
  `2^object_bits` pointers. `write_set_check_assignment` reads
  `set->allocated.elems[__CPROVER_POINTER_OBJECT(ptr)]`, and the index isn't a constant for symex.
- CBMC's SAT back end flattens every constant-size array: `--arrays-uf` defaults to "auto", but
  `solver_factory.cpp` only handles "never" and "always", so `boolbvt::unbounded_array` stays
  `U_NONE`, and `U_AUTO` (flatten only arrays up to `MAX_FLATTENED_ARRAY_SIZE` = 1000) is dead
  code. This is known upstream: diffblue/cbmc#2018 (open since 2018).
- So each such read becomes a 65536-way multiplexer over 64-bit pointers (gdb:
  `boolbvt::convert_index` <- `bv_pointerst::convert_pointer_type`, under
  `convert_goto_instructions`), and the array itself gets 65536 * 64 = 4.2 M literals.
- It only shows when a property depends on the code after the write checks (the value assertion):
  without it, the formula is trivial and CBMC never builds it.

Bisection (`u.rs`, `w.rs`, `z.rs`, `p.rs`): swaps through casts to `MaybeUninit<[u8; 1]>`,
`swap_chunk` and the `swap_nonoverlapping_short` shape, `add(0)`, `size_of_val_raw` and
pointer-to-integer comparisons are each cheap (~0.14 GB); `copy_nonoverlapping` through a
temporary costs 1 GB; the full `ptr::swap_nonoverlapping` costs 8 GB. Not yet explained: why some
write checks are cheap (probably the index or the check is simplified away).

Verify-rust-std CI passes `--object-bits 12`; with it, the Challenge 2 swap harnesses take 0.9 GB
and 5 s (ch2/r2/new-vvc/cbmc.tsv) instead of running out of memory at 10 GB.
