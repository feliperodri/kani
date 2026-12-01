// Extracted from verify-rust-std Challenge 13 (vstd-ch13/library/core/src/ffi/c_str.rs, `mod verify`)
// to run on the toolchain's own `core::ffi::CStr`, because Soteria cannot compile harnesses inside `core`.
// Changes: `proof_for_contract` -> `proof` (contracts are not checked; the harness bodies restate
// most postconditions); the `requires` of `strlen`/`from_ptr` is assumed explicitly; `is_safe` and
// `strlen` are private in core and are copied below.
#![allow(unused)]
#![feature(cstr_bytes)]
use std::ffi::{c_char, CStr, FromBytesUntilNulError, FromBytesWithNulError};

trait IsSafe { fn is_safe(&self) -> bool; }
impl IsSafe for CStr {
    // core's CStr::is_safe reads `self.inner`; the same slice is obtained by the pointer cast
    // (`to_bytes_with_nul` is not used: std asserts the invariant inside it, which would make
    // evaluating `is_safe` on an invalid `CStr` UB in `check_invariant`).
    fn is_safe(&self) -> bool {
        let bytes: &[u8] = unsafe { &*(self as *const CStr as *const [u8]) };
        let len = bytes.len();
        !bytes.is_empty() && bytes[len - 1] == 0 && !bytes[..len - 1].contains(&0)
    }
}
struct Len(usize);
impl Len { fn as_inner(&self) -> usize { self.0 } }
// The const-eval branch of core's `strlen` (the runtime branch calls libc).
unsafe fn strlen(s: *const c_char) -> Len {
    let mut len = 0;
    while unsafe { *s.add(len) } != 0 { len += 1; }
    Len(len)
}

mod verify {
    use super::*;

    // Helper: returns an arbitrary *valid* `&CStr` built from `slice`.
    //
    // `slice` is assumed to be non-empty and nul-terminated; `from_bytes_until_nul`
    // then yields the `CStr` whose nul-terminated view is the prefix of `slice`
    // up to and including its first nul. Harnesses use this to quantify over all
    // valid C strings up to the array bound. To relate a method's output back to
    // the raw input, pair it with `first_nul` below.
    fn arbitrary_cstr(slice: &[u8]) -> &CStr {
        // At a minimum, the slice has a null terminator to form a valid CStr.
        kani::assume(slice.len() > 0 && slice[slice.len() - 1] == 0);
        let result = CStr::from_bytes_until_nul(&slice);
        // Given the assumption, from_bytes_until_nul should never fail
        assert!(result.is_ok());
        let c_str = result.unwrap();
        assert!(c_str.is_safe());
        c_str
    }

    // Helper: index of the first nul in `slice`. For a slice accepted by
    // `arbitrary_cstr`, this is where the valid `CStr`'s content ends, so the
    // nul-terminated view is `slice[..=first_nul(slice)]` and the content is
    // `slice[..first_nul(slice)]`. Lets a harness check a method's output
    // against the raw input bytes, not merely against `is_safe()`.
    fn first_nul(slice: &[u8]) -> usize {
        let mut i = 0;
        while slice[i] != 0 {
            i += 1;
        }
        i
    }

    // impl Invariant for &CStr  (criterion 1)
    //
    // Fidelity of the safety invariant itself: reinterprets an arbitrary —
    // possibly invalid — byte sequence as `&CStr` and pins down exactly when
    // `is_safe()` holds, against two independent oracles. A too-loose
    // invariant (e.g. missing the interior-nul clause) passes every
    // constructor harness but fails here.
    #[kani::proof]
    #[kani::unwind(17)]
    fn check_invariant() {
        const MAX_SIZE: usize = 16;
        let string: [u8; MAX_SIZE] = kani::any();
        // Any-length subslice: covers empty, no nul, interior nul, single
        // trailing nul, and multiple nuls.
        let slice = kani::slice::any_slice_of_array(&string);

        // The exact unchecked cast from `from_bytes_with_nul_unchecked`;
        // `is_safe()` only reads initialized bytes, so evaluating it is sound
        // even when the invariant does not hold.
        let c_str: &CStr = unsafe { &*(slice as *const [u8] as *const CStr) };

        let len = slice.len();
        // Oracle #1 (structural): valid iff the FIRST nul sits at the final
        // index. Phrased with `position` — not the invariant's own form — so
        // this is an independent cross-check, not a restatement.
        let first_nul_at_end = match slice.iter().position(|&b| b == 0) {
            Some(pos) => pos == len - 1,
            None => false,
        };
        assert_eq!(c_str.is_safe(), first_nul_at_end);

        // Oracle #2 (semantic): the invariant accepts exactly the byte
        // sequences the safe constructor `from_bytes_with_nul` accepts.
        assert_eq!(c_str.is_safe(), CStr::from_bytes_with_nul(slice).is_ok());

        // Non-vacuity: both truth values of the invariant are reachable.
        kani::cover(c_str.is_safe(), "non-vacuity: a valid CStr (invariant holds) is reachable");
        kani::cover(
            !c_str.is_safe(),
            "non-vacuity: an invalid byte sequence (invariant fails) is reachable",
        );
    }

    // pub const fn from_bytes_until_nul(bytes: &[u8]) -> Result<&CStr, FromBytesUntilNulError>
    //
    // The contract does the checking; the harness feeds arbitrary slices of
    // length 0..=16 and witnesses both result branches.
    #[kani::proof] // was proof_for_contract(CStr::from_bytes_until_nul)
    #[kani::unwind(33)]
    fn check_from_bytes_until_nul() {
        const MAX_SIZE: usize = 16;
        let string: [u8; MAX_SIZE] = kani::any();
        // Covers the case of a single null byte at the end, no null bytes, as
        // well as intermediate null bytes
        let slice = kani::slice::any_slice_of_array(&string);

        let result = CStr::from_bytes_until_nul(slice);

        // Non-vacuity: both the Ok (a nul is present) and Err (no nul)
        // branches are reachable within the bounded input space.
        kani::cover(result.is_ok(), "non-vacuity: slice containing a nul yields Ok");
        kani::cover(result.is_err(), "non-vacuity: slice with no nul yields Err");
    }

    // pub const unsafe fn from_bytes_with_nul_unchecked(bytes: &[u8]) -> &CStr  (criterion 3)
    //
    // `proof_for_contract` assumes the precondition (valid C strings of total
    // length 1..=32) and verifies the `ensures` plus the raw-cast UB checks.
    // The round-trip assertion stays in the harness — not the contract — so
    // the callers that stub this function are unaffected.
    #[kani::proof] // was proof_for_contract(CStr::from_bytes_with_nul_unchecked)
    #[kani::unwind(33)]
    fn check_from_bytes_with_nul_unchecked() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        // requires (assumed, as proof_for_contract does):
        kani::assume(!slice.is_empty() && slice[slice.len() - 1] == 0 && !slice[..slice.len() - 1].contains(&0));

        let c_str = unsafe { CStr::from_bytes_with_nul_unchecked(slice) };

        // Criterion 3: the constructed CStr upholds the safety invariant
        // (also enforced by the contract's `ensures`).
        assert!(c_str.is_safe());

        // Round-trip: the nul-terminated view equals the exact input bytes.
        assert_eq!(c_str.to_bytes_with_nul(), slice);

        // Non-vacuity: both an empty and a non-empty CStr satisfy the
        // precondition.
        let len = slice.len();
        kani::cover(
            len == 1,
            "non-vacuity: an empty CStr (lone nul terminator) satisfies the precondition",
        );
        kani::cover(
            len > 1,
            "non-vacuity: a non-empty CStr (content before the nul) satisfies the precondition",
        );
    }

    // pub fn bytes(&self) -> Bytes<'_>  (criterion 2)
    //
    // `bytes` returns an opaque iterator, so it cannot carry a return-value
    // `#[ensures]` contract; its spec is behavioral and proved here: the
    // iterator yields exactly `to_bytes()`, in order, stopping at (not
    // emitting) the terminator. Driving it to exhaustion exercises every raw
    // read in `Bytes::next`.
    #[kani::proof]
    #[kani::unwind(33)]
    fn check_bytes() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        // The nul-free content view is the oracle for the iterator.
        let bytes_expected = c_str.to_bytes();
        let bytes_iterator = c_str.bytes();

        // `Iterator::eq` fails if either side is longer, so this pins both
        // the values and the length.
        assert!(bytes_iterator.eq(bytes_expected.iter().copied()));

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Non-vacuity: the equality is not vacuously comparing two empty
        // iterators.
        kani::cover(
            bytes_expected.is_empty(),
            "non-vacuity: an empty CStr (bytes() yields nothing) is reachable",
        );
        kani::cover(
            !bytes_expected.is_empty(),
            "non-vacuity: a non-empty CStr (bytes() yields >= 1 byte) is reachable",
        );
    }

    // pub const fn to_str(&self) -> Result<&str, str::Utf8Error>  (criterion 2)
    //
    // Like `bytes`, no return-value contract; behavioral spec proved here:
    // on `Ok(s)`, `s` is byte-for-byte the nul-free view `to_bytes()` — a nul
    // is itself valid UTF-8, so only this exact equality (not the Ok/Err
    // decision) shows the terminator is excluded. On `Err(e)`, the failure
    // position is a real content byte.
    #[kani::proof]
    #[kani::unwind(33)]
    fn check_to_str() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        let content = c_str.to_bytes();
        let str_result = c_str.to_str();

        match str_result {
            // Exactly the content view, terminator excluded.
            Ok(s) => assert_eq!(s.as_bytes(), content),
            // The reported failure position is a real content byte.
            Err(e) => assert!(e.valid_up_to() < content.len()),
        }

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Non-vacuity: neither match arm is vacuously satisfied.
        kani::cover(
            str_result.is_ok(),
            "non-vacuity: a CStr with valid UTF-8 content (to_str Ok) is reachable",
        );
        kani::cover(
            str_result.is_err(),
            "non-vacuity: a CStr with invalid UTF-8 content (to_str Err) is reachable",
        );
    }

    // pub const fn as_ptr(&self) -> *const c_char  (criterion 2)
    //
    // A raw pointer carries no `#[ensures]` contract; proved here instead:
    // the pointer is non-null (`#[rustc_never_returns_null_ptr]`) and valid
    // for reads of the full nul-terminated view, reproducing it byte-for-byte
    // (terminator included — unlike `bytes()`/`to_bytes()`).
    #[kani::proof]
    #[kani::unwind(33)]
    fn check_as_ptr() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        let ptr = c_str.as_ptr();
        // The nul-terminated view is the oracle for the raw buffer.
        let bytes_with_nul = c_str.to_bytes_with_nul();
        let len = bytes_with_nul.len();

        assert!(!ptr.is_null());

        // Valid for reads of `len` bytes, reproducing the nul-terminated
        // view exactly.
        unsafe {
            for i in 0..len {
                let byte_at_ptr = *ptr.add(i);
                let byte_in_cstr = bytes_with_nul[i];
                assert_eq!(byte_at_ptr as u8, byte_in_cstr);
            }
        }

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Non-vacuity: the read walk covers both a one-byte buffer and a
        // multi-iteration walk.
        kani::cover(
            len == 1,
            "non-vacuity: an empty CStr (as_ptr buffer is the lone nul) is reachable",
        );
        kani::cover(
            len > 1,
            "non-vacuity: a non-empty CStr (as_ptr buffer has content before the nul) is reachable",
        );
    }

    // pub const fn from_bytes_with_nul(bytes: &[u8]) -> Result<&Self, FromBytesWithNulError>
    //
    // Bounded at 8 (not 16 like the sibling harnesses): this contract's
    // ensures is the heaviest in the module — a three-way branch
    // characterization with two slice comparisons over an any-length
    // input — and at 16 bytes the symbolic instance (~21M clauses)
    // exceeds CI solver resources ("CBMC failed", a resource abort, not
    // a counterexample). 8 bytes preserves every behavior class the
    // contract distinguishes — Ok needs 1 byte, InteriorNul needs 2
    // (nul at a non-final index), NotNulTerminated needs 0 — with
    // headroom for multi-byte content before and after each nul; the
    // cover witnesses below re-confirm all three branches are exercised.
    // (Upstream reduced the sibling plain-proof harness to 8 for the same
    // reason: CBMC 6.10 needs ~10 GB at MAX_SIZE 16, exhausting the macOS
    // CI runners and exceeding the autoharness timeout.)
    #[kani::proof] // was proof_for_contract(CStr::from_bytes_with_nul)
    #[kani::unwind(9)]
    fn check_from_bytes_with_nul() {
        const MAX_SIZE: usize = 8;
        let string: [u8; MAX_SIZE] = kani::any();
        // Any-length subslice covers all branches: a single trailing nul
        // (Ok), an interior nul (InteriorNul), and no nul (NotNulTerminated).
        let slice = kani::slice::any_slice_of_array(&string);

        let result = CStr::from_bytes_with_nul(slice);

        // Non-vacuity at the reduced bound: every branch of the
        // contract's characterization must remain reachable.
        kani::cover(result.is_ok(), "non-vacuity: Ok branch reachable at bound 8");
        kani::cover(
            matches!(result, Err(FromBytesWithNulError::InteriorNul { .. })),
            "non-vacuity: InteriorNul branch reachable at bound 8",
        );
        kani::cover(
            matches!(result, Err(FromBytesWithNulError::NotNulTerminated)),
            "non-vacuity: NotNulTerminated branch reachable at bound 8",
        );
    }

    // pub const fn count_bytes(&self) -> usize  (criterion 2)
    //
    // The contract does the checking; arbitrary valid receivers via
    // `arbitrary_cstr`.
    #[kani::proof] // was proof_for_contract(CStr::count_bytes)
    #[kani::unwind(33)]
    fn check_count_bytes() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        let count = c_str.count_bytes();

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Non-vacuity: neither contract clause is vacuously satisfied.
        kani::cover(count == 0, "non-vacuity: an empty CStr (count_bytes == 0) is reachable");
        kani::cover(count > 0, "non-vacuity: a non-empty CStr (count_bytes > 0) is reachable");
    }

    // pub const fn to_bytes(&self) -> &[u8]  (criterion 2)
    //
    // The contract does the checking; also exercises the unsafe
    // `slice::from_raw_parts` projection in the body on every receiver.
    #[kani::proof] // was proof_for_contract(CStr::to_bytes)
    #[kani::unwind(33)]
    fn check_to_bytes() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        let bytes = c_str.to_bytes();

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Explicit end-to-end check against the raw input: `to_bytes()` is
        // exactly the content before the first nul of the generating slice
        // (not merely some `is_safe()` byte sequence).
        let end = first_nul(slice);
        assert_eq!(bytes, &slice[..end]);

        // Non-vacuity: neither contract clause is vacuously satisfied.
        kani::cover(bytes.is_empty(), "non-vacuity: an empty CStr (to_bytes() empty) is reachable");
        kani::cover(
            !bytes.is_empty(),
            "non-vacuity: a non-empty CStr (to_bytes() non-empty) is reachable",
        );
    }

    // pub const fn to_bytes_with_nul(&self) -> &[u8]  (criterion 2)
    //
    // The contract (the safety invariant pinned on the returned bytes) does
    // the checking; also exercises the unsafe cast in the body on every
    // receiver.
    #[kani::proof] // was proof_for_contract(CStr::to_bytes_with_nul)
    #[kani::unwind(33)]
    fn check_to_bytes_with_nul() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        let bytes = c_str.to_bytes_with_nul();

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Explicit end-to-end check against the raw input: the nul-terminated
        // view is exactly the input prefix up to and including the first nul.
        let end = first_nul(slice);
        assert_eq!(bytes, &slice[..=end]);

        // Non-vacuity: no contract clause is vacuously satisfied.
        kani::cover(
            bytes.len() == 1,
            "non-vacuity: an empty CStr (to_bytes_with_nul len 1) is reachable",
        );
        kani::cover(
            bytes.len() > 1,
            "non-vacuity: a non-empty CStr (to_bytes_with_nul len > 1) is reachable",
        );
    }

    // const unsafe fn strlen(ptr: *const c_char) -> UsizeNoHighBitMinusOne  (criterion 3)
    //
    // The contract pins the FIRST-nul property directly: a legal offset
    // (`< isize::MAX`) pointing at a nul, with no interior nul before it.
    // The in-harness assertions below restate that postcondition; a mutant
    // returning a later nul index now fails the contract itself (not just
    // this harness), which protects the first-nul semantics `from_ptr`
    // relies on for `is_safe`.
    #[kani::proof] // was proof_for_contract(super::strlen)
    #[kani::unwind(33)]
    fn check_strlen_contract() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        kani::assume(string.contains(&0)); // requires: is_null_terminated(ptr)
        let ptr = string.as_ptr() as *const c_char;

        let len = unsafe { strlen(ptr) }.as_inner();

        // The `#[ensures]` clause, restated: the first nul is a legal offset
        // that points at the nul terminator, with no interior nul before it.
        assert!(len < isize::MAX as usize);
        assert!(unsafe { *ptr.add(len) } == 0);
        for i in 0..len {
            assert!(unsafe { *ptr.add(i) } != 0);
        }

        // Non-vacuity: the `#[ensures]` clause is not discharged over a
        // single buffer shape.
        kani::cover(len == 0, "non-vacuity: an empty C string (strlen == 0) is reachable");
        kani::cover(len > 0, "non-vacuity: a non-empty C string (strlen > 0) is reachable");
    }

    // pub const unsafe fn from_ptr<'a>(ptr: *const c_char) -> &'a CStr  (criterion 3)
    //
    // `proof_for_contract` assumes the precondition (non-null, a nul within
    // the 32-byte buffer) and verifies the `ensures` (`is_safe()`) plus the
    // UB checks for the internal `strlen` walk and the `from_raw_parts`
    // projection.
    #[kani::proof] // was proof_for_contract(CStr::from_ptr)
    #[kani::unwind(33)]
    fn check_from_ptr_contract() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        kani::assume(string.contains(&0)); // requires: is_null_terminated(ptr)
        let ptr = string.as_ptr() as *const c_char;

        let c_str = unsafe { CStr::from_ptr(ptr) };

        // Criterion 3: the constructed CStr upholds the safety invariant
        // (also enforced by the contract's `ensures`).
        assert!(c_str.is_safe());

        // Non-vacuity: the `#[ensures]` clause is not discharged over a
        // single buffer shape.
        let len = c_str.to_bytes_with_nul().len();
        kani::cover(len == 1, "non-vacuity: an empty CStr (from_ptr of a lone nul) is reachable");
        kani::cover(
            len > 1,
            "non-vacuity: a non-empty CStr (from_ptr with content before the nul) is reachable",
        );
    }

    // pub const fn is_empty(&self) -> bool  (criterion 2)
    //
    // The contract does the checking; also exercises the unsafe first-byte
    // read in the body on every receiver.
    #[kani::proof] // was proof_for_contract(CStr::is_empty)
    #[kani::unwind(33)]
    fn check_is_empty() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        let empty = c_str.is_empty();

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Explicit end-to-end check against the raw input: the string is
        // empty iff the first nul of the generating slice is at index 0.
        assert_eq!(empty, first_nul(slice) == 0);

        // Non-vacuity: neither contract clause is vacuously satisfied.
        kani::cover(empty, "non-vacuity: an empty CStr (is_empty == true) is reachable");
        kani::cover(!empty, "non-vacuity: a non-empty CStr (is_empty == false) is reachable");
    }

    // impl ops::Index<ops::RangeFrom<usize>> for CStr  (criterion 4)
    //
    // A safe fn, so its guarantee is behavioural and proved here on the
    // defined, non-panicking path `start < len` — the branch that performs
    // the unsafe reinterpret via `from_bytes_with_nul_unchecked`. Two facts:
    // the sub-`CStr` upholds the safety invariant, and its nul-terminated
    // view is exactly the suffix `bytes[start..]` — which kills a
    // wrong-offset mutant that would still be `is_safe()`.
    #[kani::proof]
    #[kani::unwind(33)]
    fn check_index_range_from() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        // The nul-terminated view is the buffer that `index` slices from.
        let bytes = c_str.to_bytes_with_nul();
        let len = bytes.len();

        // Stay on the defined path: `index` panics for `start >= len`
        // (documented out-of-bounds behaviour). `start == len - 1` is
        // included — the suffix is then the lone nul terminator.
        let start: usize = kani::any();
        kani::assume(start < len);

        let tail = &c_str[start..];

        // Criterion 4: the produced sub-`CStr` upholds the safety invariant.
        assert!(tail.is_safe());

        // Round-trip: the tail's view is exactly the suffix `bytes[start..]`.
        assert_eq!(tail.to_bytes_with_nul(), &bytes[start..]);

        // Non-vacuity: identity slice, proper suffix, and empty/non-empty
        // sub-CStrs are all reachable.
        let tail_len = tail.to_bytes_with_nul().len();
        kani::cover(
            start == 0,
            "non-vacuity: indexing from 0 (the whole CStr, identity slice) is reachable",
        );
        kani::cover(start > 0, "non-vacuity: a proper suffix (start > 0) is reachable");
        kani::cover(
            tail_len == 1,
            "non-vacuity: a suffix that is the lone nul terminator (empty CStr) is reachable",
        );
        kani::cover(tail_len > 1, "non-vacuity: a non-empty suffix CStr is reachable");
    }
}
