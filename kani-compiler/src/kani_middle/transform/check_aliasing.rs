// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
//! Instrumentation for the aliasing checks (`-Z aliasing-checks`).
//!
//! The checks implement Tree Borrows, the aliasing model that Miri runs with
//! `-Zmiri-tree-borrows`, so a program that only Stacked Borrows rejects verifies (the `sb_only_*`
//! tests). The rules themselves live in the Kani library, which tracks the state of one
//! non-deterministically chosen byte with the watched-tag monitor
//! (`kani_core::kani_aliasing_watched`): it follows a few of that byte's tags in slots, and the
//! others by the slots above them. The tag-table monitor (`kani_core::kani_aliasing`), which keeps
//! up to 64 tags, is kept for comparison runs (`KANI_ALIASING_MONITOR=table`); the functions that
//! only pass tags along are shared. This pass (`AliasingPass`, and an `Instrumenter` per body,
//! whose `Action`s lower to calls of the library's models) gives the library what it needs:
//!
//! - Every local of reference or raw pointer type gets a ghost local holding its *tag*. Creating
//!   a reference (`&place`, `&mut place`) asks the library for a fresh tag whose parent is the
//!   tag of the pointer `place` goes through (`reborrow`). Copies and pointer-to-pointer casts keep
//!   the tag; raw pointers keep the tag of the reference they come from.
//! - Retags where Miri retags: a function's arguments at its entry, with protectors; every value
//!   that Miri validates under its default retag mode (`default_mode_retags`: aggregates, casts,
//!   copies with a retag and more) and the returned value (`return_retags`); at a call, the places
//!   it passes in place, protected for the call (`in_place_protections`), and the arguments and
//!   result at the caller's type where the callee may declare others (`caller_type_retags`,
//!   `caller_return_retags`).
//! - Every read or write of a place that goes through a single dereference of a tagged local (or
//!   of a `Box`), and every access to a local whose address is taken, calls the library to check
//!   the access and update the state, and asserts that the access breaks no rule.
//! - Calls pass the tags of up to 8 pointers in their arguments, and of up to 8 in the returned
//!   value, through a small buffer in the library, keyed by an identifier of the callee (for a
//!   direct call), of the trait method (for a call through `dyn`), or by the address of the
//!   function and a key of the function pointer type's signature (for a call through a function
//!   pointer: a call at a type whose pointers lie differently from the callee's names no callee).
//! - A pointer written to memory (through a dereference, or to a local whose address is taken or
//!   that holds pointers in an array) has its tag stored in CBMC's shadow memory, and a pointer
//!   read from memory gets the tag stored there. Every other write to memory forgets the tags in
//!   the words it overwrites. A memory intrinsic that copies values, and `realloc`, keep the tags
//!   of the pointers in the bytes they copy: by the pointers' paths for one value of a type whose
//!   pointers the paths list, otherwise in the first 8 words where the source and the
//!   destination both start at a word; the other words they write, and the whole object a large
//!   copy writes, forget their tags.
//!
//! C functions write memory without instrumentation: a call of one forgets every stored tag. The
//! head of a loop with a contract (`Action::LoopHead`, checked where each iteration ends by
//! `Action::LoopLatch`; `loop_roots`) forgets the tags stored in each object the loop may write
//! (`Action::ForgetObjects`), or every stored tag where the checks cannot name those objects.
//!
//! The library gives every allocation the same root tag, 0, while Tree Borrows keeps a tree per
//! allocation. Exposing a pointer (`expose_provenance`) therefore passes the pointer, and counts
//! only if it belongs to the tracked object. A pointer created from an integer gets the exposed
//! tag, and the library follows Tree Borrows' wildcard rules over the tracked allocation's exposed
//! tags. A local declared in a loop is a new allocation in each iteration but one CBMC object:
//! where its storage ends in a loop, an exposure of it with the unknown tag is recorded, so
//! accesses to it through pointers created from integers stop being decided.
//!
//! The pointers of a constant, and those a program reads from the initial value of a global
//! object (a static, a constant's or a promoted value's memory), have the root tag of the
//! allocation they point to, as Miri places them.
//!
//! Pointers whose provenance this pass does not follow get the *unknown* tag: pointers read from
//! memory where no tag was stored, and pointers passed to or returned by calls that the buffer
//! cannot name (a call through a function pointer to a shim, or at a type whose pointers lie
//! differently from the function's own). An access through an unknown tag to the tracked byte
//! fails as an unsupported construct, so that a harness never verifies because of what the
//! checks could not see.
//!
//! A call that a function contract replaces (`#[kani::stub_verified]`, and the inner calls of a
//! recursive function under `#[kani::proof_for_contract]`) fails as unsupported too, also inside a
//! contract clause (`Action::ReplacedCall`): the contract does not describe the function's Tree
//! Borrows events. The exception is a function with a footprint (`-Z aliasing-footprints`;
//! `FpContext` and the `Action::Fp*` actions): its proof checks the body against the footprint for
//! every caller, and its stub replays the footprint at the call, behind a gate check that only the
//! ungated mode (`-Z aliasing-footprints-ungated`) passes, where the stub soundness proof covers
//! the call.
//!
//! Not modelled yet: the `UnsafeCell` bytes of a value that ends in a trait object, of a trait
//! object whose vtable Kani did not build (one in a constant's memory) and of a value whose cells
//! form more than 64 ranges (see `Cells`), and the tags of pointers that a copy moves past its
//! first 8 words, between words that do not line up, or byte by byte.

use crate::args::{ExtraChecks, ReachabilityType};
use crate::kani_middle::abi::primitive_size;
use crate::kani_middle::attributes::KaniAttributes;
use crate::kani_middle::cell_layout::{CellLayout, CellRun, cell_layout};
use crate::kani_middle::codegen_units::CodegenUnit;
use crate::kani_middle::kani_functions::{KaniFunction, KaniHook, KaniIntrinsic, KaniModel};
use crate::kani_middle::transform::body::{
    CheckType, InsertPosition, MutableBody, SourceInstruction,
};
use crate::kani_middle::transform::check_uninit::{is_harness, raw_ptr_arg};
use crate::kani_middle::transform::rustc_intrinsics::{fmt_derive_helper_model, is_panic_function};
use crate::kani_middle::transform::{TransformPass, TransformationType};
use crate::kani_middle::{
    body_without_tail_calls, fn_def_body_without_tail_calls, has_explicit_tail_call,
};
use crate::kani_queries::QueryDb;
use rustc_middle::ty::{TyCtxt, TypingEnv, Unnormalized};
use rustc_public::abi::{
    FieldsShape, FnAbi, LayoutShape, Scalar, TagEncoding, ValueRepr, VariantsShape, WrappingRange,
};
use rustc_public::mir::alloc::{AllocId, GlobalAlloc};
use rustc_public::mir::mono::{Instance, InstanceKind};
use rustc_public::mir::visit::{Location, MirVisitor, PlaceContext};
use rustc_public::mir::{
    AggregateKind, AssertMessage, BasicBlock, BinOp, Body, BorrowKind, CastKind, ConstOperand,
    Local, Mutability, NonDivergingIntrinsic, Operand, Place, PointerCoercion, ProjectionElem,
    RawPtrKind, Rvalue, Safety, SourceInfo, Statement, StatementKind, Terminator, TerminatorKind,
    UnOp, UnwindAction, VarDebugInfoContents, WithRetag,
};
use rustc_public::rustc_internal;
use rustc_public::target::MachineInfo;
use rustc_public::ty::{
    Abi, AdtKind, Allocation, ClosureKind, ConstantKind, Discr, FnDef, GenericArgKind, GenericArgs,
    MirConst, Region, RegionKind, RigidTy, Span, Ty, TyConstKind, TyKind, UintTy,
};
use rustc_public::{CrateDef, CrateDefType};
use rustc_public_bridge::IndexedVal;
use rustc_span::Symbol;
use std::collections::hash_map::DefaultHasher;
use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};
use tracing::{debug, trace};

/// Tag values shared with `kani_core::kani_aliasing`.
const ROOT_TAG: u8 = 0;
const MAX_TAGS: u8 = 64;
const UNKNOWN_TAG: u8 = u8::MAX;
const EXPOSED_TAG: u8 = u8::MAX - 1;
/// What `aliasing_new_borrow` returns for a protected reference the checks cannot create.
const UNMODELED_TAG: u8 = u8::MAX - 2;
const ACCESS_INVALIDATED: u8 = 1;
const ACCESS_WRITE_FROZEN: u8 = 2;
const ACCESS_PROTECTOR: u8 = 3;
const ACCESS_NOT_EXPOSED: u8 = 4;
const ACCESS_UNKNOWN_TAG: u8 = 5;
const ACCESS_UNKNOWN_EXPOSED: u8 = 6;
const ACCESS_UNKNOWN_WILDCARD: u8 = 7;
const ACCESS_PROTECTED_DEALLOC: u8 = 8;
/// The watched-tag monitor's result when more tags of the tracked allocation were exposed than it
/// follows (`WATCHED_UNKNOWN_MANY_EXPOSED` in `kani_aliasing_watched_monitor!`).
const ACCESS_UNKNOWN_MANY_EXPOSED: u8 = 9;
const MSG_UNKNOWN_MANY_EXPOSED: &str = "Kani's aliasing checks cannot check this access through \
    pointers created from integers: more pointers into this allocation were exposed than the \
    watched-tag monitor follows";
/// Number of pointers in the arguments, and in the returned value, of a call whose tags are
/// passed between caller and callee (`MAX_ARG_TAGS`, `MAX_RET_TAGS` in `kani_aliasing!`).
const MAX_ARG_TAGS: usize = 8;
const MAX_RET_TAGS: usize = 8;

const MSG_INVALIDATED: &str = "Undefined Behavior: memory accessed through a reference or pointer \
    whose borrow was invalidated by a conflicting access (aliasing checks)";
const MSG_PROTECTOR: &str = "Undefined Behavior: memory written while a function runs in a way that \
    invalidates a reference passed to that function, or written through such a reference after a \
    conflicting read (aliasing checks)";
const MSG_DEALLOC_PROTECTED: &str = "Undefined Behavior: memory deallocated while a reference passed \
    to a running function points to it (aliasing checks)";
const MSG_NOT_EXPOSED: &str = "Undefined Behavior: memory accessed through a pointer created from an \
    integer, but no exposed pointer allows this access (aliasing checks)";
/// The results the checks cannot decide, reported as unsupported at the access.
const UNKNOWN_RESULTS: [(u8, &str); 3] = [
    (
        ACCESS_UNKNOWN_TAG,
        "Kani's aliasing checks do not know which reference this pointer was derived from, so \
         they cannot check this access",
    ),
    (
        ACCESS_UNKNOWN_EXPOSED,
        "Kani's aliasing checks cannot check an access through a pointer created from an \
         integer once a pointer whose tag they do not know was exposed",
    ),
    (
        ACCESS_UNKNOWN_WILDCARD,
        "Kani's aliasing checks cannot check this access through pointers created from \
         integers: its result depends on the order in which Tree Borrows visits the exposed \
         pointers",
    ),
];
const MSG_REPLACED_CALL: &str = "Kani's aliasing checks cannot check a call that a function \
    contract replaces: the contract does not describe the function's reads, retags and \
    protectors, so the checks cannot know how its body would change what the program may access";
/// A shared reference whose referent's `UnsafeCell` bytes are unknown is created over the tracked
/// byte (see `reborrow` and `Cells`).
const MSG_UNMODELED_CELLS: &str = "Kani's aliasing checks cannot check the creation of this shared \
    reference: they do not know which bytes of its referent are inside an `UnsafeCell` (a trait \
    object whose vtable Kani did not build, such as one in a constant, a value that ends in a \
    trait object, an `UnsafeCell` whose padding depends on its length, or cells in more ranges \
    than the checks compare)";
/// A function's reference argument is retagged with more than 64 tags alive (see
/// `aliasing_new_borrow_bytes`).
const MSG_UNMODELED_PROTECTOR: &str = "Kani's aliasing checks cannot check the protector of this \
    reference argument: more than 64 references are alive";
/// A reference or `Box` in an argument that the function-entry retag cannot cover.
const MSG_UNTRACKED_RETAG: &str = "Kani's aliasing checks cannot check this function: a \
    reference or Box in its arguments is nested too deeply, comes after too many pointers, or is \
    inside a slice or trait object passed by value, for them to track its tag, so they cannot \
    protect it while the function runs";
/// A reference or `Box` in an argument that the callee declares at another type, or that a call
/// through a function pointer passes, whose retag at the caller's type the checks cannot perform
/// (see `caller_type_retags`).
const MSG_CALLER_TYPE_RETAG: &str = "Kani's aliasing checks cannot check this call: they cannot \
    perform the retag that Miri performs at the caller's type on a reference or Box in an \
    argument that the callee declares at another type or that a function pointer passes";
/// A reference or `Box` in a value copied with a retag that the copy's retags cannot cover (see
/// `copy_retag_paths`).
const MSG_UNTRACKED_COPY_RETAG: &str = "Kani's aliasing checks cannot check this copy: a \
    reference or Box in the copied value is nested too deeply or comes after too many pointers \
    for them to track its tag, so they cannot perform the retag that the copy performs on it";
/// The same for a value that an aggregate, a repeat, a cast or a reborrow rvalue writes, which
/// Miri retags too (see `default_mode_retags`).
const MSG_UNTRACKED_VALUE_RETAG: &str = "Kani's aliasing checks cannot check this value: a \
    reference or Box in it is nested too deeply or comes after too many pointers for them to \
    track its tag, so they cannot perform the retag that Miri performs once the value is written";
/// The same for the returned value, which Miri retags when it copies it into the caller's place
/// (see `return_retags`).
const MSG_UNTRACKED_RETURN_RETAG: &str = "Kani's aliasing checks cannot check this return: a \
    reference or Box in the returned value is nested too deeply or comes after too many pointers \
    for them to track its tag, so they cannot perform the retag that Miri performs when it \
    copies the value into the caller's place";
/// A reference or `Box` of a call's result past the pointers whose tags a call passes back to its
/// caller (`MAX_RET_TAGS`, see `caller_return_retags`).
const MSG_RETURN_TAG_LIMIT: &str = "Kani's aliasing checks cannot check this return: a reference \
    or Box in the returned value comes after its first eight pointers, and a call passes back the \
    tags of only the first eight pointers it returns, so the checks cannot perform the retag that \
    Miri performs when it copies the value into the caller's place";
const _: () = assert!(MAX_RET_TAGS == 8, "MSG_RETURN_TAG_LIMIT names the limit");
/// A transmute whose source type holds references or `Box`es that the checks cannot match with the
/// destination's pointers (see `source_view_retag`).
const MSG_UNMODELED_TRANSMUTE: &str = "Kani's aliasing checks cannot check this transmute: Miri \
    also retags the references and Boxes of the value at its source type, and the checks cannot \
    match them with the pointers of the destination type";
/// The size above which a union (or an enum with several variants) at the start of an object makes
/// a write of more than 64 bytes into the object forget every stored tag (`aliasing_union_object`).
/// CBMC keeps an object's shadow memory as a value of the object's type, so each update of the
/// object's epoch rewrites the whole union, and from the second update on its cost grows with the
/// square of the union's size: a `MaybeUninit<[u8; N]>` local written twice takes 53 s of symbolic
/// execution at N = 512, 192 s at 1,024, 772 s at 2,048 and more than 900 s at 4,096.
const LARGE_UNION_BYTES: usize = 1024;
/// The result of the check where an iteration of a loop with a contract ends (`LoopLatch`).
const MSG_LOOP_ROOTS: &str = "Kani's aliasing checks cannot check this loop with a contract: an \
    iteration changed the permission of a reference or pointer that the state at the loop head \
    assumed only the loop's own accesses reach";
/// A predicate of `kani::alias` in a loop invariant that does not hold where the loop starts, in
/// an execution that runs the loop (`watched_fp_inv_latch` reports it after the first iteration).
const MSG_INV_ALIAS_ENTRY: &str = "Check the `kani::alias` predicates of the loop invariant before \
    entry";
const INV_CODE_ENTRY: u8 = 1;
/// A predicate of `kani::alias` in a loop invariant that does not hold where an iteration ends.
const MSG_INV_ALIAS_STEP: &str = "Check the `kani::alias` predicates of the loop invariant after \
    step";
const INV_CODE_STEP: u8 = 2;
/// A loop invariant with predicates of `kani::alias` whose closure the checks cannot call: the
/// `Fn` trait or its method is missing (the checks call it to evaluate the predicates as clauses).
const MSG_INV_ALIAS_NO_CALL: &str = "Kani's aliasing checks cannot check this loop invariant: \
    they cannot find the function that evaluates its closure";
/// A predicate of `kani::alias` in a loop invariant that no instance of the monitor decides.
const MSG_INV_ALIAS_UNDECIDED: &str = "Kani's aliasing checks cannot check this loop invariant: \
    a `kani::alias` predicate in it names a pointer whose tag they do not know, of a pointer \
    created from an integer or of a wildcard tree";
const INV_CODE_UNDECIDED: u8 = 4;
/// An edge back to the head of a loop with a contract that skips the check where iterations end.
const MSG_LOOP_BACK_EDGE: &str = "Kani's aliasing checks cannot check this loop with a contract: \
    an iteration can return to the loop head without the check where iterations end";
/// The clauses of the pointers a loop with a contract carries from one iteration to the next
/// (`Action::FpLoop`, `-Z aliasing-footprints`).
const MSG_LOOP_CARRIED_KNOWN: &str = "Kani's aliasing checks cannot check this loop with a \
    contract: a pointer that it carries from one iteration to the next has a tag the checks do \
    not know";
const MSG_LOOP_CARRIED_USABLE: &str = "Kani's aliasing checks cannot check this loop with a \
    contract: a pointer that it carries from one iteration to the next may not be usable where an \
    iteration starts";
const MSG_LOOP_CARRIED_RELATION: &str = "Kani's aliasing checks cannot check this loop with a \
    contract: an iteration changed which borrows a pointer that it carries from one iteration to \
    the next is derived from, relative to another pointer it uses";
const MSG_LOOP_CARRIED_ROOTS: &str = "Kani's aliasing checks cannot check this loop with a \
    contract: a pointer that it carries from one iteration to the next is no longer derived from \
    the borrows that the state at the loop head assumed only the loop's own accesses reach";
const MSG_WRITE_FROZEN: &str = "Undefined Behavior: memory written through a pointer with only \
    read permission, derived from a shared reference or from a mutable reference frozen by a \
    later read through another pointer (aliasing checks)";

/// The over-approximations that a result of the watched-tag monitor may be computed under, by the
/// value of its `WATCHED_ALARM_LABEL`, with the sentence that the messages of undefined behavior
/// computed under them end with (`AliasingUbCheck` in the hooks of the code generation, which
/// asserts each check once per label). The proof's no-false-alarm theorem covers a report only on
/// a run whose events are the program's own and whose earlier results were all `OK`. After the
/// head of a loop with a contract, in or after a footprint stub, and inside the call that the
/// proof of a footprint checks, the monitor's state is not the program's, so a report there may
/// describe a violation the program does not have. (After an earlier report, the run gives none:
/// `WATCHED_OPT_PRUNE`.) A report without a label is the first of its run, with none of these
/// before it.
pub const ALARM_LABELS: [(u8, &str); 3] = [
    (
        1,
        "This report may be a false alarm: Kani computed it after the head of a loop with a \
         contract, from a summary of the states that the loop's iterations may reach, which can \
         include states the program never reaches",
    ),
    (
        2,
        "This report may be a false alarm: Kani computed it from a state that a footprint stub \
         summarized, and a footprint can describe more accesses than the function makes",
    ),
    (
        3,
        "This report may be a false alarm for this harness: Kani computed it in the proof of a \
         footprint, from the state of any caller that the footprint allows, which this harness \
         may not create",
    ),
];

/// The label of a report computed from a state that the footprint stub of `function` summarized
/// (the last stub that began before it, `alarm_stub_labels`).
pub fn alarm_stub_label_text(function: &str) -> String {
    format!(
        "This report may be a false alarm: Kani computed it from a state that the footprint stub \
         of `{function}` summarized, the last stub that began before it, and a footprint can \
         describe more accesses than the function makes"
    )
}

/// The label of a report of the stub's own access, item `item` of the footprint of `function`
/// (`Action::FpItem`, the replay): the access is the footprint's, not the function's.
fn alarm_replay_label_text(function: &str, item: &str) -> String {
    format!(
        "This report may be a false alarm: Kani computed it from item `{item}` of the footprint \
         of `{function}`, which the stub replays at this call in place of the function's own \
         accesses: the call has this undefined behavior only if the function makes this access, \
         and a footprint can describe more accesses than the function makes"
    )
}

/// The text of the footprint item whose source `span` covers, as written in the attribute, with its
/// whitespace collapsed: from its kind (`rd`, `wr`, `frees`) to its closing parenthesis
/// (`wr(p[0..2])`, `rd(p.bytes[0..1])`, `rd(static m::S)`). The footprint macros give an item's
/// call the span of its source only, so the kind before it and the range after it are read from
/// the file around that span. `None` where the file's text is not there or not of that form.
fn footprint_item_text(tcx: TyCtxt, span: rustc_span::Span) -> Option<String> {
    let file = tcx.sess.source_map().lookup_source_file(span.lo());
    let text = file.src.as_ref()?;
    let bytes = text.as_bytes();
    let start = span.lo().0.checked_sub(file.start_pos.0)? as usize;
    let end = span.hi().0.checked_sub(file.start_pos.0)? as usize;
    if start > end || end > bytes.len() {
        return None;
    }
    // Back to the item's opening parenthesis, over the rest of a source's path.
    let mut open = start;
    while open > 0
        && (bytes[open - 1].is_ascii_alphanumeric() || b"_.: \t\r\n".contains(&bytes[open - 1]))
    {
        open -= 1;
    }
    if open == 0 || bytes[open - 1] != b'(' {
        return None;
    }
    let mut kind = open - 1;
    while kind > 0 && bytes[kind - 1].is_ascii_whitespace() {
        kind -= 1;
    }
    let kind_end = kind;
    while kind > 0 && (bytes[kind - 1].is_ascii_alphanumeric() || bytes[kind - 1] == b'_') {
        kind -= 1;
    }
    if !matches!(&text[kind..kind_end], "rd" | "wr" | "frees") {
        return None;
    }
    // On to its closing parenthesis, over the range.
    let mut depth = 0usize;
    let mut close = end;
    loop {
        match bytes.get(close)? {
            b'(' | b'[' => depth += 1,
            b')' if depth == 0 => break,
            b')' | b']' => depth = depth.checked_sub(1)?,
            _ => {}
        }
        close += 1;
        if close - end > 200 {
            return None;
        }
    }
    Some(text[kind..=close].split_whitespace().collect::<Vec<_>>().join(" "))
}

/// The labels of the footprint stubs of a unit (`FootprintUnit::stubbed`), by the value the
/// stub's start records in `WATCHED_ALARM_LABEL` (`watched_fp_alarm_stub`): from 16 on, in the
/// order of the functions' paths, with each function's DefId and path. A stub without one (the
/// stub of the function a unit proves, at its inner calls) records the generic label 2.
pub fn alarm_stub_labels(
    tcx: TyCtxt,
    footprints: Option<&FootprintUnit>,
) -> Vec<(u8, rustc_span::def_id::DefId, String)> {
    let Some(footprints) = footprints.filter(|_| alarm_labels_enabled()) else { return vec![] };
    let mut stubbed: Vec<(String, rustc_span::def_id::DefId)> =
        footprints.stubbed.iter().map(|def_id| (tcx.def_path_str(*def_id), *def_id)).collect();
    stubbed.sort_by(|(a, x), (b, y)| (a, x.krate, x.index).cmp(&(b, y.krate, y.index)));
    stubbed
        .into_iter()
        .zip(16u8..=u8::MAX)
        .map(|((name, def_id), value)| (value, def_id, name))
        .collect()
}

/// Whether reports of undefined behavior say when they may be false alarms (on unless
/// `KANI_ALIASING_ALARM_LABELS=0`): the watched-tag monitor gives no report after a run's first
/// (`WATCHED_OPT_PRUNE`), and its checks of undefined behavior name the over-approximation a
/// result is computed under (`ALARM_LABELS`).
pub fn alarm_labels_enabled() -> bool {
    crate::environment::var("KANI_ALIASING_ALARM_LABELS").map_or(true, |value| value != "0")
}

/// The labels that the checks of undefined behavior of a unit can carry (`ALARM_LABELS`): the
/// loop head's where the unit's instrumentation runs a loop head (`loop_head`, see
/// `AliasingPass::alarm_loop_head`), whether or not `-Z loop-contracts` is on, and the
/// footprints' with footprints.
pub fn alarm_labels(queries: &QueryDb, loop_head: bool) -> Vec<(u8, &'static str)> {
    if !alarm_labels_enabled() {
        return vec![];
    }
    let footprints = footprints_enabled(queries);
    ALARM_LABELS
        .iter()
        .filter(|(value, _)| if *value == 1 { loop_head } else { footprints })
        .copied()
        .collect()
}

// Footprint contracts (`#[kani::footprint]`, `-Z aliasing-footprints`; `kani_aliasing_footprint!`).
/// The results of accesses that only footprints give.
const ACCESS_UNKNOWN_FOOTPRINT_WILD: u8 = 10;
const ACCESS_UNKNOWN_FOOTPRINT_FREE: u8 = 11;
const ACCESS_UNKNOWN_FOOTPRINT_POST: u8 = 12;
/// A write to read-only memory that no borrow rule forbids (`read_only_write` in
/// `kani_core::kani_aliasing`): through a pointer with the root tag of a constant, a promoted
/// value, a literal or a static without interior mutability, as a pointer in a constant or in a
/// global's initial data has, or through one derived from it.
const ACCESS_READ_ONLY: u8 = 13;
const MSG_READ_ONLY: &str = "Undefined Behavior: read-only memory written: the memory of a \
    constant, a promoted value, a literal or a static without interior mutability (aliasing \
    checks)";
/// A deallocation of read-only memory, which the borrow rules may allow (`ACCESS_READ_ONLY` from
/// a deallocation's model).
const MSG_READ_ONLY_DEALLOC: &str = "Undefined Behavior: read-only memory deallocated: the memory \
    of a constant, a promoted value, a literal or a static without interior mutability (aliasing \
    checks)";
/// An atomic load that needs writable memory (an ordering other than `Relaxed`, or wider than a
/// pointer) of read-only memory (`Action::AtomicLoadWritable`).
const MSG_READ_ONLY_ATOMIC_LOAD: &str = "Undefined Behavior: atomic load of read-only memory with an \
    ordering other than `Relaxed` or wider than a pointer, which needs writable memory (aliasing \
    checks)";
/// User code entered a contract clause's specification mode.
const MSG_CLAUSE_GUARD: &str = "Kani's aliasing checks cannot check this program: it calls \
    `kani::internal::enter_contract_clause_guard`, which only the contract macros may call, and \
    which turns the checks off until the guard is dropped";
const MSG_SPEC_BALANCE: &str = "Kani's aliasing checks cannot check this program: a contract \
    clause did not end its specification mode, which would keep the checks off after the clause";
const MSG_FP_POST: &str = "Kani's aliasing checks cannot check this access in the harness of a \
    footprint proof: the call of the function whose footprint the harness proves may have \
    changed this memory's borrow state, which the proof does not follow past the call";
const MSG_FP_WILD: &str = "Kani's aliasing checks cannot check this access through a pointer \
    created from an integer: footprints do not describe such accesses, inside the proof of a \
    footprint or after a footprint stub";
const MSG_FP_FREE: &str = "Kani's aliasing checks cannot check this deallocation in the proof of \
    a footprint: it frees memory that existed when the function was called, which no `frees` item \
    of the footprint names (footprints describe the deallocation of `Box` arguments only)";
/// The end check of the proof of a footprint failed for a kept pointer.
const MSG_FP_KEEP: &str = "Footprint check failed: a pointer the function keeps (`returns`, \
    `stores`) does not have the tag or the permission its footprint declares (aliasing checks)";
/// At most this many keeps per footprint (`FP_MAX_KEEPS` of the library, and the macro's bound).
const FP_MAX_KEEPS: usize = 8;
const MSG_FP_REFINEMENT: &str = "Footprint check failed: in some state of the caller, the body \
    leaves a reference or pointer with less permission than the footprint's accesses do (aliasing \
    checks)";
/// A footprint stub or proof that returns before its checks end. The contract macros reject a `?`
/// or `return` in a clause, and evaluate the preconditions, the `old` values and the footprint's
/// conditions and ranges in closures of their own, where a `return` that a macro expands to stays:
/// this is the second line, for what neither covers (such a macro in a `modifies` target).
const MSG_FP_STUB_EARLY_RETURN: &str = "Kani's aliasing checks cannot check this call that a \
    footprint stub replaces: the stub returned before its checks ended";
const MSG_FP_PROOF_EARLY_RETURN: &str = "Kani's aliasing checks cannot check this footprint: its \
    proof returned before its end check";
const MSG_FP_INDIRECT: &str = "Kani's aliasing checks cannot check this call through a function \
    pointer or `dyn` in the proof of a footprint: the callee is the harness's choice, and other \
    callers may pass other functions";
const MSG_FP_INDIRECT_DROP: &str = "Kani's aliasing checks cannot check this drop in the proof \
    of a footprint: it may drop a trait object, whose drop the harness chose, and other callers \
    may pass other types";
/// Recursion: an inner call of the proof's target that Kani's contract instrumentation does not
/// replace by the target's stub (`kani::internal::contract_check_mode`): a call of another instance
/// of the function, whose body runs where the proof follows the body only at the top-level call.
const MSG_FP_RECURSION_INNER: &str = "Kani's aliasing checks cannot check this inner call of the \
    function whose footprint the harness proves: Kani runs the function's body there instead of \
    its contract (a call of another instance of a generic function), and the proof checks the \
    body only at the top-level call";
/// The harness's own call of the proof's target with a mode other than the check's: the check
/// closure, which runs the proof, would not run (only reachable through Kani's internal state).
const MSG_FP_TOP_MODE: &str = "Kani's aliasing checks cannot check this call of the function whose \
    footprint the harness proves: Kani's contract instrumentation does not check the function's \
    contract at this call, so its proof would not run";
/// A call of the proof's target that would start a second contract check
/// (`kani::internal::SECOND_CHECK`): the check of an earlier call ended before it.
const MSG_FP_SECOND_CHECK: &str = "Kani's aliasing checks cannot check this call of the function \
    whose footprint the harness proves: the contract check of an earlier call ended before this \
    call, which would start a second check, and Kani checks the contract of only one call per \
    harness (a second call by the harness, or a call from code that runs after the check, such as \
    the drop of an argument)";
/// A first contract check that starts on an instance of the proof's target whose frame Kani does
/// not enforce in the harness (`kani::internal::UNENFORCED_CHECK`).
const MSG_FP_UNENFORCED_CHECK: &str = "Kani's aliasing checks cannot check this call of the \
    function whose footprint the harness proves: the contract check starts on an instance of the \
    function whose `modifies` clause Kani does not enforce in this harness, which enforces the \
    clause of one instance only (the one nearest the harness on its call graph)";
/// The stub of a re-entry where fewer than two calls of the proof's target are running.
const MSG_FP_RECURSION_DEPTH: &str = "Kani's aliasing checks cannot check this stub of a recursive \
    function: it runs outside an inner call of the function whose footprint the harness proves";
/// An inner stub (the induction hypothesis) whose value havoc or clauses could cut executions.
const MSG_FP_RECURSION_HAVOC: &str = "Kani's aliasing checks cannot check this inner call of a \
    recursive function: its stub may not produce every value of its type, or its clauses may \
    assume or write, which could cut the executions of the proof";
/// A recursive function whose footprint keeps pointers or frees memory (not supported yet).
const MSG_LOOP_CONTRACT_EFFECT: &str = "Kani's aliasing checks cannot check this function: the \
    evaluation of a clause of a loop contract in it (the invariant, or the code of a \
    `loop_modifies`, `loop_decreases`, `on_entry` or `prev` clause) may write memory, assume, \
    allocate, or call a function outside Rust or without a body, which the program, which never \
    evaluates the clause, does not do";
const MSG_LOOP_CONTRACT_SHOULD_PANIC: &str = "Kani's aliasing checks cannot check this function in \
    a harness that expects a panic (`kani::should_panic`): a clause of a loop contract in it may \
    panic, and its panic would count as the expected one, while the program never evaluates the \
    clause";
const MSG_LOOP_CONTRACT_SAFETY_ONLY: &str = "Kani's aliasing checks cannot check this function with \
    `--prove-safety-only`: a clause of a loop contract in it may panic, and the flag turns a panic \
    into an assumption, which would cut the executions that reach the loop, while the program never \
    evaluates the clause";
const MSG_LOOP_CONTRACT_PERMITTED_PANIC: &str = "Kani's aliasing checks cannot check this function \
    in the check of a contract that permits a panic (`panics_if`, `panics_only_if`): a clause of a \
    loop contract in it may panic, and a permitted panic ends the execution without a failure, while \
    the program never evaluates the clause";
const MSG_FP_RECURSION_KEEPS: &str = "Kani's aliasing checks cannot check the footprint of a \
    recursive function that keeps pointers (`returns`, `stores`) or frees memory (`frees`)";
/// A footprint proof whose conditions or ranges may have an effect (`footprint_clause_effects`).
const MSG_FP_CLAUSE_EFFECT: &str = "Kani's aliasing checks cannot check this footprint: the \
    evaluation of its clauses (its conditions and ranges, those of its `where` clauses too, the \
    boxes of its `frees` items, and the code that reaches the fields it names or the pointers it \
    keeps) may write memory, assume, allocate, or call a function outside Rust or without a body, \
    which the program, which never evaluates them, does not do: the proof would check the body, \
    or its end, only in the states they leave";
/// A footprint proof whose clauses may panic in a unit where a panic ends an execution without a
/// failure (`footprint_clause_may_panic`).
const MSG_FP_CLAUSE_PANIC: &str = "Kani's aliasing checks cannot check this footprint in a harness \
    that expects a panic (`kani::should_panic`), or with `--prove-safety-only`: the evaluation of \
    its clauses may panic (an overflow, an index out of bounds, a failed `assert!`), and the panic \
    would end the execution without a failure, as the expected one or as an assumption, before \
    the body or its end, while the program never evaluates them";
const MSG_FP_UNTAGGED_ARG: &str = "Kani's aliasing checks cannot check the footprint of a function \
    with more pointers in its arguments than they pass tags for";
const MSG_FP_GENERIC: &str = "Kani's aliasing checks cannot check this call that a footprint stub \
    replaces: no harness proves the footprint of this instantiation of the generic function";
const MSG_FP_UNPROVED: &str = "Kani's aliasing checks cannot check this call that a footprint \
    stub replaces: no `proof_for_contract` harness of this crate proves the function's footprint";
const MSG_FP_PLACEMENT: &str = "Kani's aliasing checks cannot check this call that a footprint \
    stub replaces: the footprint writes memory that two of its unprotected pointer arguments \
    reach, a placement that only the generated pointer harness (`#[kani::pointer_harness]`) \
    checks";
/// The gate's check of globals (`watched_fp_gate_global_ok`): a pointer of the call points into a
/// global, which the function's body can name without the pointer.
const MSG_FP_GATE_GLOBAL: &str = "Footprint stub used: the aliasing checks rely on a function's \
    footprint here, and a pointer of the call points into a global (a static, a thread-local, or \
    the allocation of a constant or a literal), which the function can name without it: no proof \
    of the footprint covers that placement (the footprint gate)";
/// The gate's check of the escape bit (`watched_fp_gate_escape_ok`): a pointer into the tracked
/// allocation was stored in memory before the call, where the function's body may load it
/// through memory that its arguments reach, whether or not a pointer of the call points there.
const MSG_FP_GATE_ESCAPED: &str = "Footprint stub used: the aliasing checks rely on a function's \
    footprint here, and a pointer into an allocation was stored in memory before the call, where \
    the function may load it and access the allocation through it: no proof of the footprint \
    covers that (the footprint gate)";
const MSG_FP_GATE: &str = "Footprint stub used: the aliasing checks rely on a function's \
    footprint here, and footprint stubs are not proved sound yet (the footprint gate)";
/// The gate's check in the ungated mode, where the stubs are proved sound under conditions that
/// the call does not meet.
const MSG_FP_GATE_UNGATED: &str = "Footprint stub used: the aliasing checks rely on a function's \
    footprint here, and the conditions under which footprint stubs are proved sound do not hold \
    at this call (the footprint gate)";
/// The ungated mode's exclusion list (`kani_macros`' `Footprint::ungated_exclusions`, whose
/// `EXCLUDE_*` bits these are, in its order): what keeps a footprint's stubs gated in the ungated
/// mode, for the gate's message there. The last reasons are the checks' own, which the macros
/// never set: a function that may call itself, or that, or a function it may call, makes a call
/// that the checks cannot follow, which may call it again (`FP_EXCLUDE_RECURSIVE`,
/// `FpStub::owner_recursive`). A function that may run a loop with a contract is not on the list:
/// the loop theorems carry the proof's checks through the loop's abstraction to the real body
/// (the site checks of `check_loop_sites.py` pin their premises).
const FP_EXCLUSIONS: [(u16, &str); 7] = [
    (1, "a static source"),
    (2, "a `frees` item"),
    (4, "keeps (`returns`, `stores`)"),
    (
        8,
        "two or more new borrows kept (`keep_mut`, `keep_shr`) that may be below one reference \
         the function creates",
    ),
    (16, "a `same(src)` keep"),
    (32, "a `same(ret...)` keep"),
    (
        FP_EXCLUDE_RECURSIVE,
        "recursion or a call that the checks cannot follow (through a function pointer or `dyn`)",
    ),
];
/// The exclusion list's reason for the stub of a recursive function, whose gate the ungated mode
/// never lifts: inside the proof of its footprint the stub is the induction's hypothesis, and the
/// stub soundness proof covers no other call of it. A call that the checks cannot follow counts as
/// recursion (`fp_call_unresolved`).
const FP_EXCLUDE_RECURSIVE: u16 = 64;
/// The mode `REPLACE` of `kani::internal::contract_check_mode` (`kani::internal::REPLACE`): a
/// re-entry of the function under contract verification that its replacement runs.
const CONTRACT_MODE_REPLACE: u128 = 3;
/// The mode `SIMPLE_CHECK` of `kani::internal::contract_check_mode`
/// (`kani::internal::SIMPLE_CHECK`): the call that starts the check of the function under contract
/// verification.
const CONTRACT_MODE_CHECK: u128 = 2;
/// The mode `SECOND_CHECK` of `kani::internal::contract_check_mode`
/// (`kani::internal::SECOND_CHECK`): a call that would start a second check, after the check of an
/// earlier call ended. Kani's contract instrumentation fails verification there.
const CONTRACT_MODE_SECOND_CHECK: u128 = 6;
/// The mode `UNENFORCED_CHECK` of `kani::internal::contract_check_mode`
/// (`kani::internal::UNENFORCED_CHECK`): the first check starts on an instance whose `modifies`
/// clause the contract instrumentation does not enforce. Kani's contract instrumentation fails
/// verification there.
const CONTRACT_MODE_UNENFORCED_CHECK: u128 = 7;
/// The mark that ends a stub on the ungated mode's exclusion list, with the reasons in its low
/// bits (`kani_macros`' `MARK_GATE_EXCLUDED`).
const FP_MARK_GATE_EXCLUDED: u8 = 0x80;

/// The gate's message in the ungated mode for the stub of a footprint on its exclusion list,
/// for the reasons `reasons` (bits of `FP_EXCLUSIONS`; an unknown bit is named as such).
fn fp_excluded_gate_msg(reasons: u16) -> String {
    let mut names: Vec<&str> =
        FP_EXCLUSIONS.iter().filter(|(bit, _)| reasons & bit != 0).map(|(_, name)| *name).collect();
    let known = FP_EXCLUSIONS.iter().fold(0, |all, (bit, _)| all | bit);
    if reasons & !known != 0 {
        names.push("a footprint item the aliasing checks do not know");
    }
    let list = match names.split_last() {
        Some((last, [])) => last.to_string(),
        Some((last, rest)) => format!("{} and {last}", rest.join(", ")),
        None => "an item the ungated mode does not cover".to_string(),
    };
    // The macros put a footprint on the list only for items of two classes or more (static
    // sources, `frees` items, keeps), which the message names as a combination.
    let classes = [1, 2, 4 | 8 | 16 | 32].iter().filter(|class| reasons & **class != 0).count();
    let list = if classes >= 2 { format!("{list} together") } else { list };
    format!(
        "Footprint stub used: the aliasing checks rely on a function's footprint here, and the \
         ungated mode does not lift the gate of a footprint with {list}, whose stubs are not \
         proved sound yet (the footprint gate)"
    )
}
const MSG_FP_CONDITIONAL: &str = "Footprint stub used whose proof replaced functions with \
    `#[kani::stub]`: it is only as sound as those replacements";

/// A loop with a contract: its head block, its latch block, the local holding the entry snapshot
/// of the monitor, the local holding the roots and the writers' ancestors the head used, the tag
/// locals to reset at the head, the blocks of the loop, and its `usable` clauses
/// (`loop_usable`).
type LoopInfo = (
    usize,
    usize,
    Local,
    Local,
    Vec<(Local, TagValue)>,
    HashSet<usize>,
    Vec<(Local, bool)>,
    Option<LoopCarried>,
    Vec<Action>,
    HashSet<Local>,
);

/// The pointers that a loop with a contract carries from one iteration to the next
/// (`Instrumenter::loop_carried`, with footprints).
#[derive(Debug, Clone)]
struct LoopCarried {
    /// Each carried pointer: its tag local, its place, and whether the program may write
    /// through it or through a pointer derived from it.
    carried: Vec<(Local, Place, bool)>,
    /// The pointers the loop does not assign that are live at its head: their tag locals and,
    /// if the checks can name it outside enum variants, their places.
    fixed: Vec<(Local, Option<Place>)>,
    /// The key of each pointer, carried then fixed, where the loop starts (`watched_fp_loop_key`).
    entry_keys: Vec<Local>,
    /// The relations between two of those pointers that the loop keeps (`watched_fp_loop_rel`):
    /// their indices, whether `W` counts (both carried), and the ghost local that holds whether
    /// the relation held where the loop started.
    rels: Vec<(usize, usize, bool, Local)>,
}

/// A target of a loop modifies clause, as its binding names it (`Action::FpBindTargets`): a
/// pointer to it, or the place itself.
#[derive(Debug, Clone)]
enum FpTarget {
    Pointer(Place),
    Address(Place),
}

/// Where the instrumentation of a loop's carried pointers runs (`Action::FpLoop`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FpLoopAt {
    /// Where the loop starts, after its `LoopEntry`: the clauses are checked and the relations'
    /// state recorded.
    Entry,
    /// Where an iteration ends: the clauses and relations are checked.
    Latch,
    /// At the head, after the head forgets stored tags and before the roots: the carried tags are
    /// havocked.
    Head,
    /// At the head, after `LoopHead`: the `W` an earlier iteration filled, then the clauses and
    /// relations assumed.
    HeadAfter,
}

/// Top-level pass for the aliasing checks.
#[derive(Debug, Clone)]
pub struct AliasingPass {
    pub check_type: CheckType,
    pub unsupported_check_type: CheckType,
    /// The check that an access's result is decided: it fails, and stops the execution, at an
    /// access the checks cannot decide.
    pub unknown_check_type: CheckType,
    /// The check that an access's result is not undefined behavior: `check_type`, or with the
    /// watched-tag monitor and `alarm_labels_enabled`, the check that names the over-approximation
    /// a report is computed under (`ALARM_LABELS`).
    pub ub_check_type: CheckType,
    pub kani_functions: HashMap<KaniFunction, FnDef>,
    /// Whether the instrumentation of a body ran a loop head (`Action::LoopHead`) since the last
    /// `take_alarm_loop_head`. The head sets the alarm label to 1 (`watched_mark_past_loop_head`),
    /// so the code generation of the checks of the unit must assert the loop's label
    /// (`BodyTransformation::alarm_loop_head`).
    pub alarm_loop_head: std::cell::Cell<bool>,
    /// The ghost locals that the loops of the last instrumented body write (see
    /// `loop_ghost_locals`).
    pub loop_ghost_locals: Vec<(Instance, Vec<Local>)>,
    /// The ghost locals of the last instrumented body that its loops with a contract write and
    /// that codegen declares again at the head of each such loop (see
    /// `scope_loop_ghost_locals`).
    pub loop_scoped_locals: Vec<Local>,
    /// The locals that the instrumentation added to the last instrumented body: they hold the
    /// checks' state (tags, flags, the addresses and values that the models read), never a value
    /// of the program (see `TransformPass::take_checks_state_locals`).
    pub checks_state_locals: Vec<Local>,
    /// Whether the functions that can only end in a panic run without the checks (see
    /// `is_panic_only` and `PanicOnlyCheck`). Set by `panic_shortcut_enabled`, which says when
    /// the shortcut is off.
    pub skip_panic_only: bool,
    /// The results of `PanicOnlyCheck`, by function and whether it must not return.
    pub panic_only_cache: HashMap<(Instance, bool), bool>,
    /// Whether the watched-tag monitor runs (`watched_monitor`: unless the tag-table fallback is
    /// asked for). Its models are then in `kani_functions` in place of the tag table's
    /// (`select_monitor`).
    pub watched: bool,
    /// Footprint contracts (`-Z aliasing-footprints`), if enabled: what this unit's harnesses
    /// prove and what the crate's harnesses prove about each function with a footprint.
    pub footprints: Option<FootprintUnit>,
    /// The labels of this unit's footprint stubs (`alarm_stub_labels`).
    pub alarm_stub_labels: Vec<(u8, rustc_span::def_id::DefId, String)>,
    /// The check that a footprint stub was used (its own property class: the gate).
    pub footprint_gate: CheckType,
    /// The check that a footprint stub was used whose proof trusted `#[kani::stub]` replacements.
    pub footprint_conditional: CheckType,
    /// Without `-Z aliasing-footprints`, the function with a footprint whose proof this unit runs
    /// (`footprint_unchecked`): its harnesses fail closed.
    pub footprint_unchecked: Option<String>,
    /// The ungated mode (`-Z aliasing-footprints-ungated`): a footprint stub's gate check passes
    /// where the call's placement is one its proof covered.
    pub footprints_ungated: bool,
    /// Why a panic may end an execution of the unit without a failure, if it may
    /// (`panic_not_failure`). Then the panic shortcut is off (`panic_shortcut_enabled`), every
    /// function with a loop contract fails closed, and no footprint stub passes its gate.
    pub panic_not_failure: Option<PanicNotFailure>,
    /// The checks of values that run with the aliasing checks (`value_checks`), which decide what
    /// a footprint stub's value havocs must produce (`stub_havoc_complete`).
    pub value_checks: ValueChecks,
    /// The `kani_loop_modifies` bindings of the body being transformed, with the register
    /// function of their loop (from the loop contract pass, `note_loop_modifies_bindings`).
    pub loop_bindings: Vec<(Local, Instance)>,
    /// Whether CBMC's loop contracts check the loops' invariants (`-Z loop-contracts`).
    pub loop_contracts: bool,
    /// Whether the unit replaces function bodies (`unit_replaces_bodies`): the scan of the
    /// functions a loop calls reads the bodies rustc built, so the heads of loops with contracts
    /// forget every stored tag.
    pub replaces_bodies: bool,
    /// Whether every function with a contract runs its original body in this unit
    /// (`contracts_run_original`), which `ReadOnlyCheck` uses to read their bodies.
    pub contracts_original: bool,
    /// The results of `ReadOnlyCheck` for the functions it read, by function.
    pub read_only_cache: HashMap<Instance, bool>,
}

/// The checks of values that Kani runs besides the aliasing checks: of valid values
/// (`-Z valid-value-checks`) and of initialization (`-Z uninit-checks`). With them, a body's
/// output that a value havoc does not produce is undefined behavior Kani reports where it is
/// read: a byte pattern invalid for the target's type, or an uninitialized byte.
#[derive(Debug, Clone, Copy)]
pub struct ValueChecks {
    pub valid: bool,
    pub uninit: bool,
}

/// The checks of values of this run (`ValueChecks`).
pub fn value_checks(queries: &QueryDb) -> ValueChecks {
    let checks = &queries.args().ub_check;
    ValueChecks {
        valid: checks.contains(&ExtraChecks::Validity),
        uninit: checks.contains(&ExtraChecks::Uninit),
    }
}

/// Whether `unit` replaces function bodies: stubs, or a harness that replaces functions by their
/// contracts (`stub_verified`). CBMC then havocs, at a loop with a contract, what the replacements
/// write, which the scan of the bodies rustc built need not name.
pub fn unit_replaces_bodies(unit: &CodegenUnit) -> bool {
    !unit.stubs.is_empty()
        || unit.harnesses.iter().any(|harness| {
            !harness
                .def
                .tool_attrs(&["kanitool".to_string(), "stub_verified".to_string()])
                .is_empty()
        })
}

/// Whether every function with a contract runs its original body in `unit`: contracts are not
/// asserted (`--no-assert-contracts`), and no harness of the unit checks a contract
/// (`proof_for_contract`, or an automatic harness) or replaces a function by one (`stub_verified`).
/// The contract pass then sets every contract's mode to `ORIGINAL` (`FunctionWithContractPass`).
pub fn contracts_run_original(tcx: TyCtxt, queries: &QueryDb, unit: &CodegenUnit) -> bool {
    queries.args().no_assert_contracts
        && !matches!(queries.args().reachability_analysis, ReachabilityType::AllFns)
        && unit.harnesses.iter().all(|harness| {
            let attrs = KaniAttributes::for_instance(tcx, *harness);
            attrs.interpret_for_contract_attribute().is_none()
                && attrs.interpret_stub_verified_attribute().is_empty()
        })
}

/// Whether the watched-tag monitor runs: the default, with `k` exposure slots and the slots'
/// fields as masks. `KANI_ALIASING_MONITOR=table` runs the tag-table monitor instead, for
/// comparison runs, except with footprint contracts (`-Z aliasing-footprints`), which only the
/// watched-tag monitor supports; `watched-bool` (a boolean per slot and field) and `watched-v1`
/// (the two-slot version the Verus proof covers) select the watched monitor's other versions,
/// which only a library built with `KANI_WATCHED_ALL=1` has.
pub fn watched_monitor(queries: &QueryDb) -> bool {
    footprints_enabled(queries) || watched_env_monitor()
}

/// Whether the environment leaves the watched-tag monitor on (see `watched_monitor`): unless it
/// asks for the tag table.
fn watched_env_monitor() -> bool {
    crate::environment::var("KANI_ALIASING_MONITOR").map_or(true, |value| value != "table")
}

/// Whether this compilation enables footprint contracts, for `cost_opt`, which runs where no
/// `QueryDb` is at hand: recorded when the transformation of a codegen unit is set up
/// (`note_footprints`).
static FOOTPRINTS_COMPILATION: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

/// Record whether footprint contracts are enabled in this compilation (see `cost_opt`).
pub fn note_footprints(queries: &QueryDb) {
    FOOTPRINTS_COMPILATION.store(footprints_enabled(queries), std::sync::atomic::Ordering::Relaxed);
}

/// Whether footprint contracts are enabled (`-Z aliasing-footprints`).
pub fn footprints_enabled(queries: &QueryDb) -> bool {
    queries.args().unstable_features.iter().any(|feature| feature == "aliasing-footprints")
}

/// Check, on the code after the expansion of all macros, that every footprint stub starts before
/// its clauses run: the replacement closure of a function with a footprint holds the stub's start
/// (`footprint_mark(3)`) once, and no path from the closure's entry reaches a call, a drop, an
/// assertion, a branch or an exit before it. The contract macros put the start first whatever the
/// order of the contract's attributes (`expand_replace` in `kani_macros`), and the instrumentation
/// inserts it at the stub's entry anyway (`Action::FpStubStart`). Code before the mark
/// means that the macros changed: a clause there that panics or assumes would end an execution
/// before the stub's checks, so the compilation fails instead.
pub fn check_footprint_stub_starts(
    tcx: TyCtxt,
    queries: &QueryDb,
    items: &[rustc_public::mir::mono::MonoItem],
) {
    if !queries.args().ub_check.contains(&ExtraChecks::Aliasing) || !footprints_enabled(queries) {
        return;
    }
    let mut checked = HashSet::new();
    for item in items {
        let rustc_public::mir::mono::MonoItem::Fn(instance) = item else { continue };
        let Some(owner) = contract_replacement(tcx, *instance) else { continue };
        if !KaniAttributes::for_item(tcx, owner).has_footprint()
            || !checked.insert(instance.def.def_id())
        {
            continue;
        }
        let Some(body) = body_without_tail_calls(tcx, *instance) else { continue };
        if let Err((span, reason)) = stub_start_first(&body) {
            tcx.dcx().span_err(
                rustc_internal::internal(tcx, span),
                format!(
                    "Kani cannot check the footprint stub of `{}`: {reason}. A stub must start \
                     before anything its contract's clauses do; this is an error in Kani's \
                     contract macros",
                    tcx.def_path_str(owner)
                ),
            );
        }
    }
}

/// Whether the footprint stub `body` starts before anything else runs (see
/// `check_footprint_stub_starts`): the span and the reason where it does not.
fn stub_start_first(body: &Body) -> Result<(), (Span, String)> {
    let is_start = |terminator: &Terminator| match &terminator.kind {
        TerminatorKind::Call { func, args, .. } => {
            let Ok(func_ty) = func.ty(body.locals()) else { return false };
            let TyKind::RigidTy(RigidTy::FnDef(def, _)) = func_ty.kind() else { return false };
            KaniFunction::try_from(def) == Ok(KaniFunction::Model(KaniModel::FootprintMark))
                && args.first().and_then(const_uint) == Some(3)
        }
        _ => false,
    };
    let starts = body.blocks.iter().filter(|block| is_start(&block.terminator)).count();
    if starts != 1 {
        return Err((body.span, format!("the stub starts {starts} times, not once")));
    }
    let mut seen = HashSet::new();
    let mut queue = vec![0];
    while let Some(bb) = queue.pop() {
        if !seen.insert(bb) {
            continue;
        }
        let terminator = &body.blocks[bb].terminator;
        if is_start(terminator) {
            continue;
        }
        match &terminator.kind {
            TerminatorKind::Goto { target } => queue.push(*target),
            _ => {
                return Err((
                    terminator.source_info.span,
                    "this code runs before the stub starts".to_string(),
                ));
            }
        }
    }
    Ok(())
}

/// Whether CBMC's loop contracts check the loops' invariants (`-Z loop-contracts`); otherwise
/// the loops run unwound, and their invariants are not evaluated.
pub fn loop_contracts_enabled(queries: &QueryDb) -> bool {
    queries.args().unstable_features.iter().any(|feature| feature == "loop-contracts")
}

/// A way in which a panic ends an execution without a failure (`panic_not_failure`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum PanicNotFailure {
    /// A harness expects a panic (`kani::should_panic`): the panic is not a failure.
    ShouldPanic,
    /// A harness checks a contract with a `panics_if` or `panics_only_if` clause: during the check,
    /// a panic the clause permits ends the path without a failure (`panic_permitted_flag`).
    PermittedPanic,
    /// `--prove-safety-only`: Kani compiles a panic to an assumption (`codegen_assert_assume`),
    /// which ends the path without a failure.
    SafetyOnly,
}

impl PanicNotFailure {
    /// The message of the check where a function with a loop contract starts: a clause of the
    /// contract may panic where the program, which never evaluates it, does not.
    fn loop_contract_message(self) -> &'static str {
        match self {
            PanicNotFailure::ShouldPanic => MSG_LOOP_CONTRACT_SHOULD_PANIC,
            PanicNotFailure::PermittedPanic => MSG_LOOP_CONTRACT_PERMITTED_PANIC,
            PanicNotFailure::SafetyOnly => MSG_LOOP_CONTRACT_SAFETY_ONLY,
        }
    }
}

/// Why a panic may end an execution of `unit` without a failure, if it may: the one list of those
/// ways, which every rule of the aliasing checks that relies on panics being failures reads. Where
/// one applies:
/// - the panic shortcut is off (`panic_shortcut_enabled`);
/// - every function with a loop contract fails closed where it starts: a clause of the contract
///   may panic (the walk of its effects exempts panics, `region_effects`), and the panic would
///   end the executions that reach the loop, which the program, never evaluating the clause, does
///   not;
/// - no footprint stub passes its gate: its clauses may panic before the gate where the
///   function's body would not;
/// - the proof of a footprint whose clauses may panic fails closed where its closure starts
///   (`footprint_clause_may_panic`), in a harness that expects a panic or with
///   `--prove-safety-only` (whatever the harness permits): the panic would end the execution
///   before the body. Under a permitted panic alone it is no cut: a panic while a clause is
///   evaluated is never permitted.
///
/// The clauses of function contracts rely on panics being failures too, and do not read it: a
/// precondition that Kani asserts at a call, or an argument of `old`, that panics in a harness
/// that expects a panic, or with `--prove-safety-only`, ends the execution without a failure (in
/// the check of a contract that permits a panic, a clause's panic stays a failure). Kani's check
/// of contract clauses that panic covers them (upstream, kani#5372), not the aliasing checks.
///
/// Without the checks it returns at once: the pass is not run, and nothing else reads the value.
pub fn panic_not_failure(
    tcx: TyCtxt,
    queries: &QueryDb,
    unit: &CodegenUnit,
) -> Option<PanicNotFailure> {
    if !queries.args().ub_check.contains(&ExtraChecks::Aliasing) {
        return None;
    }
    // `--prove-safety-only` first: Kani compiles every panic of the unit to an assumption, while a
    // contract clause is evaluated too, so it is the way to report also where a harness permits a
    // panic (which a clause's panic never is) or expects one. Every reader treats it as strictly
    // as the others.
    if queries.args().prove_safety_only {
        return Some(PanicNotFailure::SafetyOnly);
    }
    unit.harnesses.iter().find_map(|harness| harness_panic_not_failure(tcx, queries, *harness))
}

/// The ways in which a panic may end an execution of `harness` without a failure that depend on
/// the harness (`panic_not_failure` adds the run's own, `--prove-safety-only`): it expects a panic,
/// or it checks a contract that permits one. The codegen units keep such harnesses apart from the
/// others (`group_by_stubs`), so that the rules that read `panic_not_failure` apply to them only;
/// those rules read every harness of the unit, so how the harnesses are grouped never weakens them.
///
/// Without the checks it returns at once: nothing reads the value.
pub fn harness_panic_not_failure(
    tcx: TyCtxt,
    queries: &QueryDb,
    harness: Instance,
) -> Option<PanicNotFailure> {
    if !queries.args().ub_check.contains(&ExtraChecks::Aliasing) {
        None
    } else if !harness
        .def
        .tool_attrs(&["kanitool".to_string(), "should_panic".to_string()])
        .is_empty()
    {
        Some(PanicNotFailure::ShouldPanic)
    } else if checks_contract_permitting_panics(tcx, queries, harness) {
        Some(PanicNotFailure::PermittedPanic)
    } else {
        None
    }
}

/// Whether footprint stubs whose call placement their proof covered count as verified
/// (`-Z aliasing-footprints-ungated`).
pub fn footprints_ungated(queries: &QueryDb) -> bool {
    footprints_enabled(queries)
        && queries
            .args()
            .unstable_features
            .iter()
            .any(|feature| feature == "aliasing-footprints-ungated")
}

/// What the crate's `proof_for_contract` harnesses prove about a function with a footprint.
#[derive(Debug, Clone, Default)]
pub struct FootprintProofs {
    /// Whether one of them replaces functions with `#[kani::stub]` (it trusts the replacements).
    pub uses_stubs: bool,
    /// The harnesses, each with the buffer size of its generated pointers
    /// (`#[kani::pointer_harness(N)]`, 0 if it has none), for the instantiations they call: a stub
    /// needs a proof of its own instantiation, and its placement check uses their windows.
    pub harnesses: Vec<(rustc_span::def_id::DefId, u64)>,
}

/// Footprint contracts in this codegen unit (see `AliasingPass::footprints`).
#[derive(Debug, Clone, Default)]
pub struct FootprintUnit {
    /// The function whose footprint the unit's harnesses prove (`proof_for_contract` of a function
    /// with a footprint), if any.
    pub target: Option<FnDef>,
    /// The harnesses of the unit whose pointer arguments are generated, with the buffer size.
    pub pointer_harnesses: HashMap<rustc_span::def_id::DefId, u64>,
    /// For each function of the crate with a footprint, what its proofs prove.
    pub proofs: HashMap<rustc_span::def_id::DefId, FootprintProofs>,
    /// The functions with a footprint that the unit's harnesses replace by their footprint stubs
    /// (`stub_verified`): their direct calls get the covers that detect a stub whose
    /// postcondition cuts every execution (`Action::FpCover`).
    pub stubbed: HashSet<rustc_span::def_id::DefId>,
    /// The unit's stubs, which Kani's search for recursion follows (`reenters`).
    pub stubs: crate::kani_middle::codegen_units::Stubs,
    /// Whether each instance may call itself (`reenters`), as the search found.
    pub reentry: std::cell::RefCell<HashMap<Instance, bool>>,
}

/// The footprint contracts of `unit`, if enabled.
pub fn footprint_unit(tcx: TyCtxt, queries: &QueryDb, unit: &CodegenUnit) -> Option<FootprintUnit> {
    if !footprints_enabled(queries) {
        return None;
    }
    let mut footprints = FootprintUnit { stubs: unit.stubs.clone(), ..Default::default() };
    // Every proof of a function with a footprint in the crate: a stub of that function relies on
    // them (which instantiations they prove, their windows, whether they use `#[kani::stub]`).
    for item in tcx.hir_free_items() {
        let def_id = item.owner_id.def_id.to_def_id();
        let attributes = KaniAttributes::for_item(tcx, def_id);
        let Some(target) = attributes.interpret_for_contract_attribute() else { continue };
        let target_id = rustc_internal::internal(tcx, target.def_id());
        if !KaniAttributes::for_item(tcx, target_id).has_footprint() {
            continue;
        }
        let proofs = footprints.proofs.entry(target_id).or_default();
        proofs.uses_stubs |= attributes.has_stubs();
        proofs.harnesses.push((def_id, attributes.pointer_harness().unwrap_or(0)));
    }
    // The units are keyed by the contract their harnesses check (`codegen_units.rs`), so every
    // harness of a unit proves the same footprint, or none; the instrumentation of the whole unit
    // depends on it.
    let targets: Vec<Option<FnDef>> = unit
        .harnesses
        .iter()
        .map(|harness| {
            KaniAttributes::for_instance(tcx, *harness)
                .interpret_for_contract_attribute()
                .filter(|target| KaniAttributes::for_def_id(tcx, target.def_id()).has_footprint())
        })
        .collect();
    if let Some(first) = targets.first() {
        if targets.iter().any(|target| target != first) {
            tcx.dcx().err(
                "Kani's aliasing checks cannot check this crate: the harnesses of one codegen unit \
                 prove different footprints",
            );
        }
        footprints.target = *first;
    }
    for harness in &unit.harnesses {
        for target in
            KaniAttributes::for_instance(tcx, *harness).interpret_stub_verified_attribute()
        {
            let target_id = rustc_internal::internal(tcx, target.def_id());
            if KaniAttributes::for_item(tcx, target_id).has_footprint() {
                footprints.stubbed.insert(target_id);
            }
        }
    }
    for harness in &unit.harnesses {
        if let Some(n) = KaniAttributes::for_instance(tcx, *harness).pointer_harness() {
            footprints
                .pointer_harnesses
                .insert(rustc_internal::internal(tcx, harness.def.def_id()), n);
        }
    }
    Some(footprints)
}

/// Without `-Z aliasing-footprints`, the function with a footprint whose proof the unit's
/// harnesses run, if any: the proof would not check the footprint, which stubs rely on.
pub fn footprint_unchecked(tcx: TyCtxt, queries: &QueryDb, unit: &CodegenUnit) -> Option<String> {
    if footprints_enabled(queries) {
        return None;
    }
    unit.harnesses.iter().find_map(|harness| {
        KaniAttributes::for_instance(tcx, *harness)
            .interpret_for_contract_attribute()
            .filter(|target| KaniAttributes::for_def_id(tcx, target.def_id()).has_footprint())
            .map(|target| crate::kani_middle::strip_local_crate_prefix(target.name()))
    })
}

/// The default number of exposure slots of the watched-tag monitor.
const DEFAULT_EXPOSE_SLOTS: u8 = 3;

/// What the harness passes to the watched-tag monitor's initialization (`watched_aliasing_initialize`):
/// `16 * version + k`, with version 1 for `KANI_ALIASING_MONITOR=watched-v1`, 2 for `watched-bool`
/// and 3 for `watched` (also `watched-mask`), and `k` the number of exposure slots,
/// `KANI_ALIASING_EXPOSE_SLOTS` (default 3, at most 4).
fn watched_config() -> u8 {
    let monitor = crate::environment::var("KANI_ALIASING_MONITOR").unwrap_or_default();
    if monitor == "watched-v1" {
        return 0x12;
    }
    let k = crate::environment::var("KANI_ALIASING_EXPOSE_SLOTS")
        .ok()
        .and_then(|value| value.parse::<u8>().ok())
        .unwrap_or(DEFAULT_EXPOSE_SLOTS)
        .min(4);
    let version = if monitor == "watched-bool" { 0x20 } else { 0x30 };
    version | k
}

/// Whether the watched-tag monitor's loops get `usable` clauses (`Action::LoopUsable`): only with
/// `KANI_ALIASING_LOOP_USABLE=1`, for development. The clause's check where an iteration ends
/// reports the access after the loop as soon as an iteration makes it fail, even when the loop's
/// exit cannot reach it (`ok_loop_disabled_ref_dead_write_after`); without the clauses, that
/// access is checked where it runs.
fn loop_usable_enabled() -> bool {
    crate::environment::var("KANI_ALIASING_LOOP_USABLE").is_ok_and(|value| value == "1")
}

/// The watched-tag monitor's options (`WATCHED_OPT_*` of `kani_aliasing_watched!`): the cost
/// option that `KANI_ALIASING_COST_OPTS` turns on, `poison` (8), and `prune` (16), on with
/// `alarm_labels_enabled`. `WATCHED_OPT_TMUT` (2) is only sound when no pointer is created from an
/// integer, so only `WatchedUnitPass` sets it.
fn watched_opts() -> u32 {
    let cost: u32 =
        [("poison", 8)].iter().filter(|(name, _)| cost_opt(name)).map(|(_, bit)| bit).sum();
    cost | if alarm_labels_enabled() { 16 } else { 0 }
}

/// The cost options the watched-tag monitor runs with unless `KANI_ALIASING_COST_OPTS` says
/// otherwise, each described where it applies: `poison` (a "cannot check" result makes the
/// monitor answer `OK` from then on instead of assuming), `noreach` and `nocheck` (codegen: the
/// checks of the monitor's own code, see `is_watched_mask_model`) and `noexp` (`WatchedUnitPass`).
const WATCHED_DEFAULT_COST_OPTS: [&str; 4] = ["poison", "noreach", "nocheck", "noexp"];

/// Whether the cost option `name` is on: `KANI_ALIASING_COST_OPTS` is a comma-separated list of
/// them (`none`, or any name that is not an option, turns them all off). Unset, the watched-tag
/// monitor gets `WATCHED_DEFAULT_COST_OPTS` and the tag-table monitor none. With footprint
/// contracts (`-Z aliasing-footprints`) every option is off: the stub soundness proof and the
/// footprint tests cover the monitor without them, and `tmut` (which `noexp` brings)
/// restricts the slots a retag may fill, which that proof does not cover.
pub fn cost_opt(name: &str) -> bool {
    if FOOTPRINTS_COMPILATION.load(std::sync::atomic::Ordering::Relaxed) {
        return false;
    }
    match crate::environment::var("KANI_ALIASING_COST_OPTS") {
        Ok(value) => value.split(',').any(|item| item.trim() == name),
        Err(_) => watched_env_monitor() && WATCHED_DEFAULT_COST_OPTS.contains(&name),
    }
}

/// The models of the watched-tag monitor that replace the tag-table monitor's
/// (`kani_core::kani_aliasing_watched!`). The others are shared.
const WATCHED_MODELS: [(KaniModel, KaniModel); 30] = [
    (KaniModel::AliasingAccess, KaniModel::WatchedAccess),
    (KaniModel::AliasingAccessBytes, KaniModel::WatchedAccessBytes),
    (KaniModel::AliasingAccessCount, KaniModel::WatchedAccessCount),
    (KaniModel::AliasingAccessUnsized, KaniModel::WatchedAccessUnsized),
    (KaniModel::AliasingCellIndex, KaniModel::WatchedCellIndex),
    (KaniModel::AliasingDealloc, KaniModel::WatchedDealloc),
    (KaniModel::AliasingDropTag, KaniModel::WatchedDropTag),
    (KaniModel::AliasingEndProtector, KaniModel::WatchedEndProtector),
    // The watched-tag monitor's end of a protector also ends the protection.
    (KaniModel::AliasingEndInPlaceProtector, KaniModel::WatchedEndProtector),
    (KaniModel::AliasingExpose, KaniModel::WatchedExpose),
    (KaniModel::AliasingFrameEnter, KaniModel::WatchedFrameEnter),
    (KaniModel::AliasingInitialize, KaniModel::WatchedInitialize),
    (KaniModel::AliasingLoopEntry, KaniModel::WatchedLoopEntry),
    (KaniModel::AliasingLoopHead, KaniModel::WatchedLoopHead),
    (KaniModel::AliasingLoopLatch, KaniModel::WatchedLoopLatch),
    (KaniModel::AliasingLoopRootObject, KaniModel::WatchedLoopRootObject),
    (KaniModel::AliasingLoopRootTag, KaniModel::WatchedLoopRootTag),
    (KaniModel::AliasingLoopRootPtr, KaniModel::WatchedLoopRootPtr),
    (KaniModel::AliasingLoopRootRange, KaniModel::WatchedLoopRootRange),
    (KaniModel::AliasingLoopRoots, KaniModel::WatchedLoopRoots),
    (KaniModel::AliasingNewBorrow, KaniModel::WatchedNewBorrow),
    (KaniModel::AliasingNewBorrowBytes, KaniModel::WatchedNewBorrowBytes),
    (KaniModel::AliasingNewBorrowCell, KaniModel::WatchedNewBorrowCell),
    (KaniModel::AliasingNewBorrowUnsized, KaniModel::WatchedNewBorrowUnsized),
    (KaniModel::AliasingNoteExposed, KaniModel::WatchedNoteExposed),
    (KaniModel::AliasingReadOutsideCells, KaniModel::WatchedReadOutsideCells),
    (KaniModel::AliasingReadOutsideCell, KaniModel::WatchedReadOutsideCell),
    (KaniModel::AliasingReturn, KaniModel::WatchedReturn),
    (KaniModel::AliasingStoreTag, KaniModel::WatchedStoreTag),
    (KaniModel::AliasingWriteTags, KaniModel::WatchedWriteTags),
];

/// The Kani functions the instrumentation calls: with `watched`, each model of the tag-table
/// monitor is mapped to its watched-tag counterpart, so that the instrumentation itself is the
/// same for both monitors.
pub fn select_monitor(
    mut functions: HashMap<KaniFunction, FnDef>,
    watched: bool,
) -> HashMap<KaniFunction, FnDef> {
    if watched {
        for (table, watched) in WATCHED_MODELS {
            let def = *functions
                .get(&KaniFunction::Model(watched))
                .unwrap_or_else(|| panic!("the Kani library lacks the model {watched:?}"));
            functions.insert(KaniFunction::Model(table), def);
        }
    }
    functions
}

impl TransformPass for AliasingPass {
    fn transformation_type() -> TransformationType
    where
        Self: Sized,
    {
        TransformationType::Instrumentation
    }

    fn is_enabled(&self, query_db: &QueryDb) -> bool
    where
        Self: Sized,
    {
        query_db.args().ub_check.contains(&ExtraChecks::Aliasing)
    }

    /// Tree Borrows events happen when the program runs code, and Kani encodes a quantifier by the
    /// value of its predicate, which the program does not run: the predicate's code is left out.
    /// The program's own calls of the same functions keep their checks.
    fn instruments_executions_only(&self) -> bool {
        true
    }

    fn transform(&mut self, tcx: TyCtxt, body: Body, instance: Instance) -> (bool, Body) {
        trace!(function=?instance.name(), "transform");
        // Kani functions are not instrumented, nor is any function of the aliasing model's
        // module (its helpers and the monitor have no marker): instrumenting the model would
        // recurse.
        if !is_instrumented(instance) {
            return (false, body);
        }
        if self.skip_panic_only
            && is_panic_only(instance)
            && PanicOnlyCheck::new(tcx, &mut self.panic_only_cache).fails(instance, true, 0)
        {
            // Every execution that enters this function fails a property (`PanicOnlyCheck`), so
            // checking what it does first cannot turn a failure into a success. It and its
            // callees run in spec mode, where the monitor does nothing; the failure ends the
            // execution, so it never leaves.
            let mut body = MutableBody::from(body);
            let instrumenter = Instrumenter::new(tcx, &body, instance, self);
            let mut source = if body.blocks()[0].statements.is_empty() {
                SourceInstruction::Terminator { bb: 0 }
            } else {
                SourceInstruction::Statement { idx: 0, bb: 0 }
            };
            instrumenter.insert(
                &mut body,
                Action::Spec { enter: true },
                &mut source,
                InsertPosition::Before,
            );
            return (true, body.into());
        }
        let replacement = contract_replacement(tcx, instance);
        let mut fp = self.footprint_context(tcx, instance, replacement);
        if let Some(stub) = &mut fp.stub {
            stub.havoc_complete = stub_havoc_complete(tcx, &body, self.value_checks);
            stub.clause_assumes = stub_clause_effects(tcx, &body);
        }
        let body =
            if fp.enabled { self.prepare_footprint_body(tcx, body, instance, &fp) } else { body };
        let dead_after_call = dead_after_call_temps(&body);
        let dead_at_storage_dead = dead_at_storage_dead(&body);
        // Only with the watched-tag monitor (the tag-table monitor keeps its entry tags), not where
        // the unit replaces bodies (the check reads the callees' bodies rustc built), not with
        // footprint contracts (whose proofs and stubs describe a function's entry retags and
        // protectors), and only for a function whose callers pass exactly its parameters' types:
        // not a shim, nor a closure body, which `FnMut::call_mut` and `FnOnce::call_once` of an
        // `Fn` closure reach with `&mut F` where it takes `&F`.
        let read_only_entry = self.watched
            && !self.replaces_bodies
            && !fp.enabled
            && matches!(instance.kind, InstanceKind::Item)
            && arg_layout(tcx, instance) == ArgLayout::Locals
            && !may_hold_pointer(tcx, body.locals()[0].ty)
            && ReadOnlyCheck::new(tcx, &mut self.read_only_cache, self.contracts_original)
                .body_reads_only(&body, 0);
        let mut body = MutableBody::from(body);
        let stub_start = fp.stub.is_some() && holds_stub_start(&body);
        let mut instrumenter = Instrumenter::new(tcx, &body, instance, self);
        instrumenter.read_only_entry = read_only_entry;
        instrumenter.dead_after_call = dead_after_call;
        instrumenter.dead_at_storage_dead = dead_at_storage_dead;
        instrumenter.spec_locals = loop_invariant_locals(tcx, body.blocks(), body.locals());
        instrumenter.fp = fp.clone();
        instrumenter.modifies_bindings = loop_modifies_bindings(tcx, &body);
        instrumenter.modifies_temps = loop_modifies_temps(&body, &instrumenter.modifies_bindings);
        if fp.enabled && self.watched {
            instrumenter.release_spec_addresses(&body);
        }
        instrumenter.automatic_footprint = automatic_footprint_target(tcx, instance);
        instrumenter.stub_start = stub_start;
        // On the code of the proof's closure as the contract macros wrote it: the passes before
        // this one add the instrumentation of other checks (initialization, for example), whose
        // writes to their own state are no effect of the footprint's clauses. Where a panic ends
        // an execution without a failure, a clause that may panic cuts as an effect does. A
        // permitted panic does not, without `--prove-safety-only` (with it, the unit's way is
        // `SafetyOnly`, `panic_not_failure`): a panic while a clause is evaluated is never
        // permitted (the flag of a permitted panic holds only at clause depth 0,
        // `panic_permitted_flag`, and the macros evaluate every footprint clause in a bracket,
        // `bracket_clause_expr`).
        let panic_cut = matches!(
            self.panic_not_failure,
            Some(PanicNotFailure::ShouldPanic | PanicNotFailure::SafetyOnly)
        );
        instrumenter.fp_clause_effect = if !holds_proof_begin(&body) {
            None
        } else {
            match instance.body().map(MutableBody::from) {
                None => Some(MSG_FP_CLAUSE_EFFECT),
                Some(original) if footprint_clause_effects(tcx, &original) => {
                    Some(MSG_FP_CLAUSE_EFFECT)
                }
                Some(original) if panic_cut && footprint_clause_may_panic(tcx, &original) => {
                    Some(MSG_FP_CLAUSE_PANIC)
                }
                Some(_) => None,
            }
        };
        let first_ghost = body.locals().len();
        instrumenter.run(&mut body, is_harness(instance, tcx) || is_automatic_harness(instance));
        self.loop_ghost_locals = loop_ghost_locals(tcx, &body, first_ghost);
        self.scope_loop_ghost_locals(tcx, &mut body);
        // A footprint stub starts at its entry, before anything its clauses do, whatever the order
        // of the contract's attributes and wherever its start's mark is (the macros put it first,
        // which `check_footprint_stub_starts` checks; `Action::FpStubStart`). Only a body that
        // holds the mark: the unreachable body that Kani gives a contract closure the unit does
        // not use (`FunctionWithContractPass`) does not start a stub.
        if stub_start {
            let mut instrumenter = Instrumenter::new(tcx, &body, instance, self);
            instrumenter.fp = fp.clone();
            let mut source = if body.blocks()[0].statements.is_empty() {
                SourceInstruction::Terminator { bb: 0 }
            } else {
                SourceInstruction::Statement { idx: 0, bb: 0 }
            };
            instrumenter.insert(
                &mut body,
                Action::FpStubStart,
                &mut source,
                InsertPosition::Before,
            );
        }
        // A replaced call whose function has a footprint is a footprint stub, which replays the
        // footprint's events (`Action::FpMark`); any other fails closed: its accesses are unknown.
        if replacement.is_some() && fp.stub.is_none() {
            // Before anything the replacement does, including its precondition check: an
            // assumption in its `ensures` clause must not make the failure unreachable.
            let instrumenter = Instrumenter::new(tcx, &body, instance, self);
            let mut source = if body.blocks()[0].statements.is_empty() {
                SourceInstruction::Terminator { bb: 0 }
            } else {
                SourceInstruction::Statement { idx: 0, bb: 0 }
            };
            instrumenter.insert(
                &mut body,
                Action::ReplacedCall,
                &mut source,
                InsertPosition::Before,
            );
        }
        self.checks_state_locals = (first_ghost..body.locals().len()).collect();
        (true, body.into())
    }

    fn take_generated_loop_modifies(&mut self) -> Vec<(Instance, Vec<Local>)> {
        std::mem::take(&mut self.loop_ghost_locals)
    }

    fn take_loop_scoped_locals(&mut self) -> Vec<Local> {
        std::mem::take(&mut self.loop_scoped_locals)
    }

    fn take_checks_state_locals(&mut self) -> Vec<Local> {
        std::mem::take(&mut self.checks_state_locals)
    }

    fn take_alarm_loop_head(&mut self) -> bool {
        self.alarm_loop_head.replace(false)
    }

    fn note_loop_modifies_bindings(&mut self, bindings: &[(Local, Instance)]) {
        self.loop_bindings = bindings.to_vec();
    }
}

/// What footprint contracts change in the instrumentation of one body (`Instrumenter::fp`).
#[derive(Debug, Clone, Default)]
struct FpContext {
    /// Footprint contracts are enabled (`-Z aliasing-footprints`).
    enabled: bool,
    /// The unit's harnesses prove a footprint: allocations (no caller's tag is above new memory)
    /// and calls through function pointers (the harness chose the callee) are instrumented.
    proof_unit: bool,
    /// The body is the function whose footprint the unit proves: its entry and return are those of
    /// the proof.
    target: bool,
    /// The body is a footprint stub: the closure that replaces a call of a function with a
    /// footprint.
    stub: Option<FpStub>,
    /// The body is part of the contract machinery of a function with a footprint (its contract
    /// closures and the helpers `kani_force_fn_once`, `kani_force_fn_once_with_args`,
    /// `kani_register_contract`): it has no entry retags. Those closures and helpers do not exist
    /// in the program; their entry retags would protect reborrows of the function's arguments that
    /// the function itself does not make, which the footprint cannot describe.
    transparent: bool,
    /// The body is contract machinery other than the modifies wrapper (whose statements are the
    /// function's body): its copies with retag move the function's arguments and result between
    /// the closures and helpers, and are not retags of the function either.
    machinery: bool,
    /// The body is a function that a footprint stub replaces in this unit: at its entry, after
    /// its entry retags, the placement check of the ungated mode runs on its pointer arguments,
    /// with the window of the generated pointer harnesses that prove it at this instantiation
    /// (0 if none, `Action::FpArg`).
    stub_args: Option<u64>,
    /// The body is contract machinery of the function whose footprint the unit proves, and that
    /// function may call itself (`reenters`): its re-entries run its stub
    /// (`kani::internal::contract_check_mode`).
    owner_recursive: bool,
}

/// The pointer that a footprint hook names (`Instrumenter::fp_pointer`): the type of the place
/// that holds it, its path in that place, the pointer's place, its pointee and its tag.
struct FpPointer {
    holder_ty: Ty,
    suffix: Vec<PathElem>,
    ptr: Place,
    pointee: Ty,
    tag: TagValue,
}

/// What a footprint stub needs to know about the proofs of its function.
#[derive(Debug, Clone, Default)]
struct FpStub {
    /// The stub replaces the inner calls of the recursive function whose footprint the unit
    /// proves: it must run inside a call of that function (`MSG_FP_RECURSION_DEPTH`), with a value
    /// havoc and clauses that cannot cut the proof's executions (`MSG_FP_RECURSION_HAVOC`).
    recursion: bool,
    /// The buffer size of the largest generated pointer harness that proves the footprint at
    /// this instantiation, 0 if none does, or if the function has a pointer argument the
    /// generated harness does not generate (the window of the stub's placement check).
    window: u64,
    /// A proof of the footprint used `#[kani::stub]`: it trusted the replacements' accesses.
    conditional: bool,
    /// A proof harness of the crate proves the footprint at this instantiation, the only one its
    /// proof covers: for a function that is not generic, any `proof_for_contract` harness of it.
    proved_instance: bool,
    /// The function is generic (for the message when no harness proves the footprint).
    generic: bool,
    /// Every value havoc of the replacement can produce every value of its type
    /// (`stub_havoc_complete`): the ungated mode passes the gate only then.
    havoc_complete: bool,
    /// The replacement's clauses may reach `kani::assume`, other than the assumption of the
    /// postconditions, or may write memory outside its own frames (`stub_clause_effects`): the
    /// ungated mode never passes the gate then.
    clause_assumes: bool,
    /// The instantiation the stub replaces, as the covers name it (`fp_owner_instance_id`).
    instance_id: String,
    /// The function may call itself (`reenters`, with the unit's stubs): its proof relies on its
    /// own stub at its inner calls, which the stub soundness proof does not cover, so the ungated
    /// mode never passes the gate (`FP_EXCLUDE_RECURSIVE`). Passing it needs the recursion of the
    /// proofs' own units, whose stubs may differ. So may a function that, or a function it may
    /// call, makes a call that the checks cannot follow (`fp_call_unresolved`).
    owner_recursive: bool,
    /// The function's name, and the value its stub's start records in `WATCHED_ALARM_LABEL`
    /// (`alarm_stub_labels`, 2 if it has none), for the labels of the reports after it.
    owner_name: String,
    alarm_label: u8,
    /// The kinds of the items of the ungated mode's lifted classes that the stub has
    /// (`fp_lifted_kinds`, as the bits of the exclusion list's names), set when the actions of
    /// its body are known.
    lifted_kinds: u16,
    /// What the function, or a function it may call, has that no stub theorem covers together
    /// with those items (`fp_combined_features`): a loop with a contract or a `kani::alias`
    /// predicate (recursion is `owner_recursive`).
    owner_combined: u8,
}

impl AliasingPass {
    /// Declare the ghost locals that a loop with a contract writes at the loop's head, instead of
    /// adding them to the loop's write set (`loop_ghost_locals`).
    ///
    /// Codegen declares every local of a function once, at its entry, so for CBMC's contract
    /// instrumentation of a loop (DFCC) the checks' locals that the loop writes are locals of the
    /// enclosing function: each of them must be in the loop's write set, and every assignment to
    /// one is checked against that write set, whose size is their number. In a loop that carries
    /// a pointer, or calls functions, that is hundreds of checks against hundreds of targets, and
    /// most of the formula. A local that the loop declares itself is neither in its write set
    /// nor checked. Declaring it at the head gives it an arbitrary value there, which is what the
    /// write set's havoc at the head gives it, so the loop's abstraction is the same: the head is
    /// where every iteration starts from.
    ///
    /// Only the locals that no path from an exit of the loop reads before writing them: CBMC's
    /// instrumentation runs the head once from the state where the loop starts and once from
    /// the havoc, and the two runs meet after the loop, where the value of a local the head
    /// declared need not be the one of the run that reaches it. A local that code after the loop
    /// reads (the tag of a pointer the loop assigns, say) stays in the write set. And only loops
    /// that neither contain nor are contained in another loop with a contract: in a nested loop,
    /// a local of the outer loop that the inner one writes is a local of the enclosing scope for
    /// the inner loop, and stays in its write set as before. And only loops whose head no jump
    /// skips: codegen emits the blocks in reverse postorder in one scope, where a declaration
    /// lasts until the function ends, so CBMC turns a jump from a block before the head to one
    /// after it into a jump through the head's declarations (and the loop's contract
    /// instrumentation there).
    fn scope_loop_ghost_locals(&mut self, tcx: TyCtxt, body: &mut MutableBody) {
        if self.loop_ghost_locals.is_empty() {
            return;
        }
        let heads = loop_heads_by_register(tcx, body);
        let all_heads: Vec<usize> = heads.values().flatten().copied().collect();
        let nested: HashSet<usize> = all_heads
            .iter()
            .copied()
            .filter(|head| {
                let mine = natural_loop(body.blocks(), *head);
                all_heads.iter().any(|other| {
                    *other != *head
                        && (mine.contains(other)
                            || natural_loop(body.blocks(), *other).contains(head))
                })
            })
            .collect();
        let loops = std::mem::take(&mut self.loop_ghost_locals);
        let live_in = live_in_blocks(body.blocks());
        // The position of each block in the order codegen emits them (`reverse_postorder` of
        // codegen): the heads that a jump from a block before them to one after them skips.
        let order = reverse_postorder_blocks(body.blocks());
        let position: HashMap<usize, usize> =
            order.iter().enumerate().map(|(position, bb)| (*bb, position)).collect();
        let skipped: HashSet<usize> = all_heads
            .iter()
            .copied()
            .filter(|head| {
                let Some(at) = position.get(head) else { return true };
                order.iter().any(|bb| {
                    position[bb] < *at
                        && body.blocks()[*bb].terminator.successors().iter().any(|succ| {
                            *succ != *head && position.get(succ).is_some_and(|p| p > at)
                        })
                })
            })
            .collect();
        for (register_fn, locals) in loops {
            let Some(loop_heads) = heads.get(&register_fn) else {
                self.loop_ghost_locals.push((register_fn, locals));
                continue;
            };
            if loop_heads.iter().any(|head| nested.contains(head) || skipped.contains(head)) {
                self.loop_ghost_locals.push((register_fn, locals));
                continue;
            }
            // The locals live where the loop exits.
            let mut live_after: HashSet<Local> = HashSet::new();
            for head in loop_heads {
                let in_loop = natural_loop(body.blocks(), *head);
                for bb in &in_loop {
                    for succ in body.blocks()[*bb].terminator.successors() {
                        if !in_loop.contains(&succ) {
                            live_after.extend(live_in[succ].iter().copied());
                        }
                    }
                }
            }
            let (locals, kept): (Vec<Local>, Vec<Local>) =
                locals.into_iter().partition(|local| !live_after.contains(local));
            if !kept.is_empty() {
                self.loop_ghost_locals.push((register_fn, kept));
            }
            for head in loop_heads {
                let span = body.blocks()[*head].terminator.source_info.span;
                for local in locals.iter().rev() {
                    let stmt = Statement {
                        kind: StatementKind::StorageLive(*local),
                        source_info: crate::kani_middle::transform::body::synthetic_source_info(
                            span,
                        ),
                    };
                    let mut source = if body.blocks()[*head].statements.is_empty() {
                        SourceInstruction::Terminator { bb: *head }
                    } else {
                        SourceInstruction::Statement { idx: 0, bb: *head }
                    };
                    body.insert_stmt(stmt, &mut source, InsertPosition::Before);
                }
            }
            self.loop_scoped_locals.extend(locals);
        }
    }

    /// Whether `instance` may call itself: the search for recursion of Kani's contract
    /// instrumentation (`find_reentry_path`), with the unit's stubs, by which a re-entry of the
    /// function under contract verification runs its replacement. A cache keeps the answers.
    fn reenters(&self, tcx: TyCtxt, instance: Instance) -> bool {
        let Some(footprints) = &self.footprints else { return false };
        if let Some(found) = footprints.reentry.borrow().get(&instance) {
            return *found;
        }
        let found = super::contracts::find_reentry_path(tcx, instance, &footprints.stubs).is_some();
        footprints.reentry.borrow_mut().insert(instance, found);
        found
    }

    /// The footprint context of `instance`'s body, which `replacement` says is the replacement of
    /// calls of a function with a contract (`contract_replacement`).
    fn footprint_context(
        &self,
        tcx: TyCtxt,
        instance: Instance,
        replacement: Option<rustc_span::def_id::DefId>,
    ) -> FpContext {
        let Some(footprints) = &self.footprints else { return FpContext::default() };
        let mut fp = FpContext {
            enabled: true,
            proof_unit: footprints.target.is_some(),
            target: false,
            stub: None,
            transparent: contract_machinery_owner(tcx, instance)
                .is_some_and(|owner| KaniAttributes::for_item(tcx, owner).has_footprint()),
            machinery: false,
            stub_args: None,
            owner_recursive: false,
        };
        fp.machinery = fp.transparent && !is_modifies_wrapper(tcx, instance);
        // Recursion: the contract closures of the function the unit proves, if it may call
        // itself. Only closures: their parent arguments are the function's, while the helpers that
        // the contract macros define in its body have generic arguments of their own.
        let target = footprints.target.map(|target| rustc_internal::internal(tcx, target.def_id()));
        if fp.transparent
            && let Some(owner) = contract_closure(tcx, instance, true)
            && Some(owner) == target
        {
            fp.owner_recursive = fp_owner_instance(tcx, owner, instance)
                .is_none_or(|owner| self.reenters(tcx, owner));
        }
        if let RigidTy::FnDef(def, _) =
            instance.ty().kind().rigid().cloned().unwrap_or(RigidTy::Bool)
            && footprints.target == Some(def)
        {
            fp.target = true;
        }
        if let RigidTy::FnDef(def, _) =
            instance.ty().kind().rigid().cloned().unwrap_or(RigidTy::Bool)
            && let owner = rustc_internal::internal(tcx, def.def_id())
            && footprints.stubbed.contains(&owner)
        {
            let proofs = footprints.proofs.get(&owner).cloned().unwrap_or_default();
            let window = if footprint_args_generated(tcx, owner, instance) {
                proved_window(tcx, owner, instance, &proofs.harnesses).unwrap_or(0)
            } else {
                0
            };
            fp.stub_args = Some(window);
        }
        if let Some(owner) = replacement
            && KaniAttributes::for_item(tcx, owner).has_footprint()
        {
            let proofs = footprints.proofs.get(&owner).cloned().unwrap_or_default();
            let proved = proved_window(tcx, owner, instance, &proofs.harnesses);
            let window = if footprint_args_generated(tcx, owner, instance) {
                proved.unwrap_or(0)
            } else {
                0
            };
            // In the unit that proves the function's footprint, its replacement runs only at its
            // re-entries (`kani::internal::contract_check_mode`): it is the stub of an inner call.
            fp.stub = Some(FpStub {
                recursion: Some(owner) == target,
                window,
                conditional: proofs.uses_stubs,
                proved_instance: proved.is_some(),
                generic: tcx.generics_of(owner).count() != 0,
                havoc_complete: false,
                clause_assumes: true,
                instance_id: fp_owner_instance_id(tcx, owner, instance),
                owner_recursive: fp_owner_instance(tcx, owner, instance).is_none_or(|owner| {
                    self.reenters(tcx, owner) || fp_call_unresolved(tcx, owner)
                }),
                owner_name: tcx.def_path_str(owner),
                alarm_label: self
                    .alarm_stub_labels
                    .iter()
                    .find(|(_, def_id, _)| *def_id == owner)
                    .map_or(2, |(value, _, _)| *value),
                lifted_kinds: 0,
                owner_combined: fp_owner_instance(tcx, owner, instance)
                    .map_or(FP_COMBINED_UNKNOWN, |owner| fp_combined_features(tcx, owner)),
            });
        }
        fp
    }

    /// `body` before its instrumentation, with what footprint contracts change in it: a harness
    /// with a generated pointer harness gets its pointer arguments (`generate_pointers`).
    fn prepare_footprint_body(
        &self,
        tcx: TyCtxt,
        body: Body,
        instance: Instance,
        fp: &FpContext,
    ) -> Body {
        let mut body = MutableBody::from(body);
        if let Some(footprints) = &self.footprints
            && let Some(target) = footprints.target
            && fp.proof_unit
            && is_harness(instance, tcx)
            && let Some(n) = footprints
                .pointer_harnesses
                .get(&rustc_internal::internal(tcx, instance.def.def_id()))
            // The exception of the stub's placement check for this harness relies on every call of
            // the target in it getting the generated pointers: a call through a helper would not.
            && !self.generate_pointers(&mut body, target, *n)
        {
            tcx.dcx().span_err(
                rustc_internal::internal(tcx, instance.def.span()),
                "a `#[kani::pointer_harness]` harness must call the function whose contract it \
                 proves directly",
            );
        }
        if let Some(footprints) = &self.footprints
            && fp.proof_unit
            && !footprints.pointer_harnesses.is_empty()
        {
            self.cover_extent_queries(&mut body);
        }
        body.into()
    }

    /// In a unit with a generated pointer harness, before each query of Kani's memory predicates
    /// (`is_allocated`, which `kani::mem` and the quantifiers' ranges use): whether it asks about
    /// bytes past the window of the harness's buffer (`watched_fp_gen_extent`), and a cover of
    /// the answer (`kani_metadata::FOOTPRINT_PROOF_EXTENT_COVER`). The record does not count a
    /// generated proof whose results satisfy it: the buffer's extent is not a caller's, so a
    /// clause that sees it can cut, at a placement, executions that a caller's state runs, and
    /// the placement covers cannot tell. The same for bytes outside the allocation the query's
    /// pointer points into (`watched_fp_gen_outside`, `FOOTPRINT_PROOF_OUTSIDE_COVER`), for the
    /// separate-allocations case too: the separate cover's allocations end where their pointees do.
    fn cover_extent_queries(&self, body: &mut MutableBody) {
        let hook = self.kani_functions[&KaniFunction::Hook(KaniHook::IsAllocated)];
        let extent_def = self.kani_functions[&KaniFunction::Model(KaniModel::WatchedFpGenExtent)];
        let extent = Instance::resolve(extent_def, &GenericArgs(vec![])).unwrap();
        let outside_def = self.kani_functions[&KaniFunction::Model(KaniModel::WatchedFpGenOutside)];
        let outside = Instance::resolve(outside_def, &GenericArgs(vec![])).unwrap();
        let cover_def = self.kani_functions[&KaniFunction::Hook(KaniHook::FootprintCover)];
        let cover = Instance::resolve(cover_def, &GenericArgs(vec![])).unwrap();
        let calls: Vec<usize> = (0..body.blocks().len())
            .filter(|bb| match &body.blocks()[*bb].terminator.kind {
                TerminatorKind::Call { func, .. } => {
                    fn_def(body, func).is_some_and(|(def, _)| def == hook)
                }
                _ => false,
            })
            .collect();
        // The calls are found again by their terminator: inserting before one moves it to a new
        // block.
        for bb in calls {
            let TerminatorKind::Call { args, .. } = body.blocks()[bb].terminator.kind.clone()
            else {
                unreachable!()
            };
            let span = body.blocks()[bb].terminator.source_info.span;
            let copy = |operand: &Operand| match operand {
                Operand::Move(place) => Operand::Copy(place.clone()),
                other => other.clone(),
            };
            let mut source = SourceInstruction::Terminator { bb };
            let beyond = body.new_local(Ty::bool_ty(), span, Mutability::Not);
            body.insert_call(
                &extent,
                &mut source,
                InsertPosition::Before,
                vec![copy(&args[0]), copy(&args[1])],
                Place::from(beyond),
            );
            let msg = body.new_str_operand(kani_metadata::FOOTPRINT_PROOF_EXTENT_COVER, span);
            let ret = unit_place(body, span);
            body.insert_call(
                &cover,
                &mut source,
                InsertPosition::Before,
                vec![Operand::Move(Place::from(beyond)), msg],
                ret,
            );
            // And whether it asks about bytes outside the allocation it points into, which the
            // separate cover's allocations end at (`watched_fp_gen_outside`).
            let out = body.new_local(Ty::bool_ty(), span, Mutability::Not);
            body.insert_call(
                &outside,
                &mut source,
                InsertPosition::Before,
                vec![copy(&args[0]), copy(&args[1])],
                Place::from(out),
            );
            let msg = body.new_str_operand(kani_metadata::FOOTPRINT_PROOF_OUTSIDE_COVER, span);
            let ret = unit_place(body, span);
            body.insert_call(
                &cover,
                &mut source,
                InsertPosition::Before,
                vec![Operand::Move(Place::from(out)), msg],
                ret,
            );
        }
    }

    /// The generated pointer harness (`#[kani::pointer_harness(N)]`): before each
    /// call of `target` in the harness, each argument that is a raw pointer or a reference to a
    /// sized type becomes either itself or an aligned pointer into one buffer of `n` bytes with
    /// arbitrary contents, whose pointee lies inside it (`kani::internal::footprint_gen`). The
    /// proof then covers every relative placement of those arguments within `n` bytes.
    fn generate_pointers(&self, body: &mut MutableBody, target: FnDef, n: u64) -> bool {
        let gen_def = self.kani_functions[&KaniFunction::Model(KaniModel::FootprintGen)];
        let any_raw_def = self.kani_functions[&KaniFunction::Hook(KaniHook::AnyRaw)];
        let span = body.blocks()[0].terminator.source_info.span;
        let words = n.div_ceil(16);
        let buf_ty = Ty::try_new_array(Ty::unsigned_ty(UintTy::U128), words).unwrap();
        let buf = body.new_local(buf_ty, span, Mutability::Mut);
        let calls: Vec<usize> = (0..body.blocks().len())
            .filter(|bb| match &body.blocks()[*bb].terminator.kind {
                TerminatorKind::Call { func, .. } => {
                    fn_def(body, func).is_some_and(|(def, _)| def == target)
                }
                _ => false,
            })
            .collect();
        if calls.is_empty() {
            return false;
        }
        let mut source = if body.blocks()[0].statements.is_empty() {
            SourceInstruction::Terminator { bb: 0 }
        } else {
            SourceInstruction::Statement { idx: 0, bb: 0 }
        };
        let any_raw =
            Instance::resolve(any_raw_def, &GenericArgs(vec![GenericArgKind::Type(buf_ty)]))
                .unwrap();
        body.insert_call(&any_raw, &mut source, InsertPosition::Before, vec![], Place::from(buf));
        let raw = body.insert_assignment(
            Rvalue::AddressOf(RawPtrKind::Mut, Place::from(buf)),
            &mut source,
            InsertPosition::Before,
        );
        let buf_ptr = body.insert_ptr_cast(
            Operand::Move(Place::from(raw)),
            Ty::unsigned_ty(UintTy::U8),
            Mutability::Mut,
            &mut source,
            InsertPosition::Before,
        );
        // The window of `n` bytes at the buffer's start or at its end (`footprint_gen_buffer`):
        // some execution of the proof has each generated pointer's allocation start where its
        // pointee does, and some has it end there, as a caller's allocation may.
        let window_def = self.kani_functions[&KaniFunction::Model(KaniModel::FootprintGenBuffer)];
        let window_fn = Instance::resolve(window_def, &GenericArgs(vec![])).unwrap();
        let window_ptr = body.new_local(
            Ty::new_ptr(Ty::unsigned_ty(UintTy::U8), Mutability::Mut),
            span,
            Mutability::Mut,
        );
        let buf_size = body.new_uint_operand((words * 16) as u128, UintTy::Usize, span);
        let window_len = body.new_uint_operand(n as u128, UintTy::Usize, span);
        body.insert_call(
            &window_fn,
            &mut source,
            InsertPosition::Before,
            vec![Operand::Copy(Place::from(buf_ptr)), buf_size, window_len],
            Place::from(window_ptr),
        );
        let buf_ptr = window_ptr;
        // The calls are found again by their terminator: inserting before one moves it to a new
        // block.
        for bb in calls {
            let mut source = SourceInstruction::Terminator { bb };
            let TerminatorKind::Call { args, .. } = body.blocks()[bb].terminator.kind.clone()
            else {
                unreachable!()
            };
            let mut new_args = args.clone();
            // The generated pointers, in order, for the record of their placement.
            let mut generated = vec![];
            for arg in new_args.iter_mut() {
                let ty = arg.ty(body.locals()).unwrap();
                if !generated_pointer(ty) {
                    continue;
                }
                let generate =
                    Instance::resolve(gen_def, &GenericArgs(vec![GenericArgKind::Type(ty)]))
                        .unwrap();
                let dest = body.new_local(ty, span, Mutability::Mut);
                let len = body.new_uint_operand(n as u128, UintTy::Usize, span);
                body.insert_call(
                    &generate,
                    &mut source,
                    InsertPosition::Before,
                    vec![arg.clone(), Operand::Copy(Place::from(buf_ptr)), len],
                    Place::from(dest),
                );
                *arg = Operand::Move(Place::from(dest));
                generated.push((dest, ty));
            }
            // Where each generated pointer is, before the call (`watched_fp_gen_note`).
            let note_def = self.kani_functions[&KaniFunction::Model(KaniModel::WatchedFpGenNote)];
            let note = Instance::resolve(note_def, &GenericArgs(vec![])).unwrap();
            for (index, (dest, _)) in generated.iter().enumerate() {
                let thin = body.insert_ptr_cast(
                    Operand::Copy(Place::from(*dest)),
                    Ty::unsigned_ty(UintTy::U8),
                    Mutability::Not,
                    &mut source,
                    InsertPosition::Before,
                );
                let ret = unit_place(body, span);
                let args = vec![
                    Operand::Move(Place::from(thin)),
                    Operand::Copy(Place::from(buf_ptr)),
                    body.new_uint_operand(index as u128, UintTy::U8, span),
                    body.new_uint_operand(n as u128, UintTy::Usize, span),
                ];
                body.insert_call(&note, &mut source, InsertPosition::Before, args, ret);
            }
            let mut terminator = body.blocks()[source.bb()].terminator.clone();
            let callee = match &terminator.kind {
                TerminatorKind::Call { func, .. } => {
                    fn_def(body, func).and_then(|(def, args)| Instance::resolve(def, &args).ok())
                }
                _ => None,
            };
            if let TerminatorKind::Call { args, .. } = &mut terminator.kind {
                *args = new_args;
            }
            body.replace_terminator(&source, terminator);
            // After the call returns: the generated proof of `n` bytes returned from a call of
            // this instantiation (the ungated mode's record needs it for placements in the window).
            if let Some(callee) = callee {
                let cover_def = self.kani_functions[&KaniFunction::Hook(KaniHook::FootprintCover)];
                let cover = Instance::resolve(cover_def, &GenericArgs(vec![])).unwrap();
                let msg = body.new_str_operand(
                    &format!(
                        "{}{n}{}{}",
                        kani_metadata::FOOTPRINT_PROOF_GENERATED_COVER_PREFIX,
                        kani_metadata::FOOTPRINT_GENERATED_COVER_BYTES,
                        instance_cover_id(callee)
                    ),
                    span,
                );
                let ret = unit_place(body, span);
                let mut after = SourceInstruction::Terminator { bb: source.bb() };
                body.insert_call(
                    &cover,
                    &mut after,
                    InsertPosition::After,
                    vec![bool_operand(true, span), msg],
                    ret,
                );
                // And one cover per relative placement of the generated pointers in the buffer
                // that the window admits, each reached by an execution that returns with its
                // pointers there: the record counts the proof only if every one is, since a
                // precondition can cut every execution of a placement. With more placements than
                // `FP_MAX_PLACEMENTS`, none: the record does not count the proof.
                let sizes: Vec<Option<(u64, u64)>> = generated
                    .iter()
                    .map(|(_, ty)| {
                        let pointee = ty.kind().builtin_deref(true)?.ty;
                        let shape = pointee.layout().ok()?.shape();
                        Some((shape.size.bytes() as u64, shape.abi_align))
                    })
                    .collect();
                if let Some(sizes) = sizes.into_iter().collect::<Option<Vec<_>>>()
                    && let Some(keys) = generated_placements(&sizes, n)
                {
                    let place_def =
                        self.kani_functions[&KaniFunction::Model(KaniModel::WatchedFpGenPlacement)];
                    let placement = Instance::resolve(place_def, &GenericArgs(vec![])).unwrap();
                    let index = body.new_local(Ty::usize_ty(), span, Mutability::Not);
                    let args = vec![
                        body.new_uint_operand(generated.len() as u128, UintTy::U8, span),
                        body.new_uint_operand(n as u128, UintTy::Usize, span),
                    ];
                    body.insert_call(
                        &placement,
                        &mut after,
                        InsertPosition::After,
                        args,
                        Place::from(index),
                    );
                    let total = keys.len();
                    for (number, key) in keys.into_iter().enumerate() {
                        let key = body.new_uint_operand(key as u128, UintTy::Usize, span);
                        let reached = body.insert_binary_op(
                            BinOp::Eq,
                            Operand::Copy(Place::from(index)),
                            key,
                            &mut after,
                            InsertPosition::After,
                        );
                        let msg = body.new_str_operand(
                            &format!(
                                "{}{n}{}{}{}{number} of {total}",
                                kani_metadata::FOOTPRINT_PROOF_PLACEMENT_COVER_PREFIX,
                                kani_metadata::FOOTPRINT_GENERATED_COVER_BYTES,
                                instance_cover_id(callee),
                                kani_metadata::FOOTPRINT_PLACEMENT_COVER_INDEX,
                            ),
                            span,
                        );
                        let ret = unit_place(body, span);
                        body.insert_call(
                            &cover,
                            &mut after,
                            InsertPosition::After,
                            vec![Operand::Move(Place::from(reached)), msg],
                            ret,
                        );
                    }
                }
            }
        }
        true
    }
}

/// At most this many placement covers per call of a generated pointer harness.
const FP_MAX_PLACEMENTS: usize = 1024;

/// The relative placements in the buffer of `n` bytes of the pointers that the generated pointer
/// harness makes, each with its pointee's size and alignment in `sizes` (in order), with at least
/// two of them in the buffer: the numbers `watched_fp_gen_placement` gives them (with `w = n + 1`,
/// the sum over those in the buffer of `(1 + offset - min) * w^i`). Every aligned placement of
/// those in the buffer whose pointees fit gives one; `None` if there are more than
/// `FP_MAX_PLACEMENTS`, more pointers than the library records (8), or a number would overflow.
fn generated_placements(sizes: &[(u64, u64)], n: u64) -> Option<Vec<u64>> {
    let k = sizes.len();
    if !(2..=8).contains(&k) {
        return None;
    }
    let w = n.checked_add(1)?;
    let mut scales = vec![1u64];
    for _ in 1..k {
        scales.push(scales.last()?.checked_mul(w)?);
    }
    // The aligned offsets at which each pointer fits in the buffer.
    let offsets: Vec<Vec<u64>> = sizes
        .iter()
        .map(|(size, align)| {
            let align = (*align).max(1);
            (0..n).step_by(align as usize).filter(|offset| offset + size <= n).collect()
        })
        .collect();
    let mut keys = std::collections::BTreeSet::new();
    for subset in 1u32..(1 << k) {
        if subset.count_ones() < 2 {
            continue;
        }
        let members: Vec<usize> = (0..k).filter(|i| subset & (1 << i) != 0).collect();
        // Every combination of the members' offsets (an odometer over their offset lists).
        if members.iter().any(|&i| offsets[i].is_empty()) {
            continue;
        }
        let mut at = vec![0usize; members.len()];
        'combinations: loop {
            let chosen: Vec<u64> = members.iter().zip(&at).map(|(&i, &j)| offsets[i][j]).collect();
            let min = *chosen.iter().min()?;
            let mut key = 0u64;
            for (&i, offset) in members.iter().zip(&chosen) {
                key = key.checked_add((1 + offset - min).checked_mul(scales[i])?)?;
            }
            keys.insert(key);
            if keys.len() > FP_MAX_PLACEMENTS {
                return None;
            }
            // The next combination, if any.
            let mut digit = 0;
            loop {
                if digit == members.len() {
                    break 'combinations;
                }
                at[digit] += 1;
                if at[digit] < offsets[members[digit]].len() {
                    break;
                }
                at[digit] = 0;
                digit += 1;
            }
        }
    }
    Some(keys.into_iter().collect())
}

/// Whether the generated pointer harness generates an argument of type `ty`: a raw pointer to a
/// sized type aligned to at most 16 bytes (its buffer's alignment). References keep the
/// harness's own pointers: the stub's placement check only counts unprotected sources, and a
/// reference whose entry retag protects all its bytes is not one (`footprint_args_generated`).
fn generated_pointer(ty: Ty) -> bool {
    let kind = ty.kind();
    if !kind.is_raw_ptr() {
        return false;
    }
    let pointee = kind.builtin_deref(true).unwrap().ty;
    pointee.layout().is_ok_and(|layout| {
        let shape = layout.shape();
        shape.is_sized() && shape.abi_align <= 16
    })
}

/// Whether the generated pointer harness generates every argument of `owner` that can be an
/// unprotected source (see `generated_pointer`): otherwise its proof does not cover every
/// placement of those sources, and the stub's placement check has no exception for it. Arguments
/// without pointers do not matter, nor do references whose entry retag protects every byte
/// (`&mut T` with `T: Unpin`, `&T` with `T: Freeze`), which the placement check does not count,
/// if their pointees hold no pointers (`protected_reference`).
fn footprint_args_generated(
    tcx: TyCtxt,
    owner: rustc_span::def_id::DefId,
    instance: Instance,
) -> bool {
    let Some(args) = owner_args(tcx, instance) else { return false };
    let args = tcx.mk_args(&args);
    let sig = tcx.instantiate_bound_regions_with_erased(
        tcx.fn_sig(owner).instantiate(tcx, args).skip_normalization(),
    );
    sig.inputs().iter().all(|input| {
        let input = tcx
            .normalize_erasing_regions(TypingEnv::fully_monomorphized(), Unnormalized::new(*input));
        let stable = rustc_internal::stable(input);
        generated_pointer(stable) || holds_no_pointers(stable, 0) || protected_reference(tcx, input)
    })
}

/// Whether a reference argument of type `ty` is protected at every byte of its pointee by its
/// entry retag: `&mut T` with `T: Unpin` and `T: UnsafeUnpin` (the predicate of the retag,
/// `Instrumenter::is_unpin`: a manual `Unpin` impl on a type that holds a `PhantomPinned` does not
/// make its `&mut` protected), `&T` with `T: Freeze` (the stub's placement check does not count
/// it). Its pointee must also hold no pointers: the generated pointer harness places the
/// reference, not the pointers stored in its pointee, which the ungated mode's placement check
/// counts as pointers it does not generate (`stored_pointers`).
fn protected_reference<'tcx>(tcx: TyCtxt<'tcx>, ty: rustc_middle::ty::Ty<'tcx>) -> bool {
    use rustc_middle::ty::TyKind as InternalTyKind;
    let typing_env = TypingEnv::fully_monomorphized();
    let no_pointers =
        |pointee: rustc_middle::ty::Ty<'tcx>| holds_no_pointers(rustc_internal::stable(pointee), 0);
    match ty.kind() {
        InternalTyKind::Ref(_, pointee, mutability) if mutability.is_mut() => {
            pointee.is_unpin(tcx, typing_env)
                && pointee.is_unsafe_unpin(tcx, typing_env)
                && no_pointers(pointee)
        }
        InternalTyKind::Ref(_, pointee, _) => {
            pointee.is_freeze(tcx, typing_env) && no_pointers(pointee)
        }
        _ => false,
    }
}

/// The generic arguments of `owner` at `instance`, without regions: `instance` is a closure of
/// `owner`'s contract (the arguments of the function that encloses it), or `owner` itself.
fn owner_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance,
) -> Option<Vec<rustc_middle::ty::GenericArg<'tcx>>> {
    use rustc_middle::ty::TyKind as InternalTyKind;
    let internal = rustc_internal::internal(tcx, instance);
    match tcx.type_of(internal.def_id()).instantiate(tcx, internal.args).skip_normalization().kind()
    {
        InternalTyKind::Closure(_, closure_args) => Some(
            closure_args
                .as_closure()
                .parent_args()
                .iter()
                .map(|arg| tcx.erase_and_anonymize_regions(*arg))
                .collect(),
        ),
        // The function itself (the body that calls a footprint stub's closure).
        InternalTyKind::FnDef(_, args) => Some(
            args.skip_binder().iter().map(|arg| tcx.erase_and_anonymize_regions(arg)).collect(),
        ),
        _ => None,
    }
}

/// The `proof_for_contract` harnesses among `harnesses` that prove the footprint stub
/// `instance` (a closure of `owner`): all of them if `owner` is not generic, else those that call
/// `owner` directly at the stub's instantiation (a proof covers the instantiation it calls only).
/// `None` if there is none, else the largest buffer of their generated pointers (the window of
/// the stub's placement check: another instantiation's generated harness does not cover this one).
fn proved_window(
    tcx: TyCtxt,
    owner: rustc_span::def_id::DefId,
    instance: Instance,
    harnesses: &[(rustc_span::def_id::DefId, u64)],
) -> Option<u64> {
    use rustc_middle::mir::TerminatorKind as InternalTerminator;
    use rustc_middle::ty::TyKind as InternalTyKind;
    let generic = tcx.generics_of(owner).count() != 0;
    let wanted = if generic { Some(owner_args(tcx, instance)?) } else { None };
    let proves = |harness: &rustc_span::def_id::DefId| {
        let Some(wanted) = &wanted else { return true };
        if !tcx.is_mir_available(*harness) {
            return false;
        }
        let mir = tcx.optimized_mir(*harness);
        mir.basic_blocks.iter().any(|block| match &block.terminator.kind {
            InternalTerminator::Call { func, .. } => match func.ty(&mir.local_decls, tcx).kind() {
                InternalTyKind::FnDef(def, args) if def == owner => {
                    let args: Vec<_> = args
                        .skip_binder()
                        .iter()
                        .map(|arg| tcx.erase_and_anonymize_regions(arg))
                        .collect();
                    &args == wanted
                }
                _ => false,
            },
            _ => false,
        })
    };
    harnesses.iter().filter(|(harness, _)| proves(harness)).map(|(_, window)| *window).max()
}

/// One step of a path to a pointer inside a local of aggregate type.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum PathElem {
    Field(usize),
    Downcast(usize),
    /// An element of an array; the pointers in arrays are only tracked in shadow memory.
    Index(usize),
}

/// A pointer-typed place that has its own tag local: a local, or a field of a local, reached
/// without dereferencing.
type PathKey = (Local, Vec<PathElem>);

/// The path of the fields and variants of a projection that reaches into a local without
/// dereferencing or indexing (`PathElem`), if it does.
fn field_path(projection: &[ProjectionElem]) -> Option<Vec<PathElem>> {
    projection
        .iter()
        .map(|elem| match elem {
            ProjectionElem::Field(index, _) => Some(PathElem::Field(*index)),
            ProjectionElem::Downcast(variant) => Some(PathElem::Downcast(variant.to_index())),
            _ => None,
        })
        .collect()
}

/// Bounds on the pointers tracked inside one aggregate local.
const MAX_PATH_DEPTH: usize = 8;
const MAX_PATHS_PER_LOCAL: usize = 16;
/// How deep `may_hold_retag` looks into the parts of a value the bounds above leave out, and how
/// many pointers function entry enumerates in each such part to fail in their own enum variants.
const MAX_RETAG_SEARCH_DEPTH: usize = 32;
const MAX_CUT_PATHS: usize = 64;
/// How many levels below a `Box` its pointer is: `Box.0: BoxRaw`, `BoxRaw.0: NonNull`,
/// `NonNull.0: pattern type`, field 0 of which is the pointer (the path that `retag_kind` takes for
/// the pointer of a `Box`).
const BOX_POINTER_DEPTH: usize = 4;

/// How the callers of a function list the tags of the pointers in its arguments (`arg_slots`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ArgLayout {
    /// As the function's arguments: each argument local is a root of `flat_paths`.
    Locals,
    /// A closure body. Its arguments are separate locals, but every caller passes the environment
    /// and then the other arguments as one tuple (the rust-call ABI of `Fn::call`,
    /// `FnMut::call_mut` and `FnOnce::call_once`, whether called directly, through `dyn` or
    /// through a shim), and lists the tags of that tuple's `flat_paths`.
    Tupled,
    /// An async closure body, whose callers' layout the checks do not model: only the
    /// environment's slots are known, and the pointers of the other arguments have none.
    EnvOnly,
}

/// How Miri retags the pointer at a path: a reference, or the pointer inside a `Box` with the
/// global allocator, which is retagged like a mutable reference but only weakly protected.
#[derive(Debug, Clone, Copy)]
struct RetagKind {
    is_shared: bool,
    is_box: bool,
}

/// The retags that Miri's validation of a transmuted value at its source type performs
/// (`copy_op_allow_transmute` validates the destination's bytes at the source type, then at the
/// destination type, both with the retag mode in force).
#[derive(Debug, Clone)]
enum SourceView {
    /// The source and the destination each hold one pointer, at `path` in the destination, which
    /// Miri retags like this first, as the source type's pointer: a retag of a pointer to
    /// `pointee` (the source's pointee type) at the destination pointer's address, if that is not
    /// the destination's pointee type (`RetagSite::pointee`).
    Retag { path: Vec<PathElem>, kind: RetagKind, pointee: Option<Ty> },
    /// The destination holds no pointer (integers, say): the tags of Miri's retags at the source
    /// type are stripped by the validation at the destination type, so the retags only read
    /// through the source's references and `Box`es, at `paths` of the source operand, each with
    /// its kind (`source_reads`).
    ReadSource { paths: Vec<(Vec<PathElem>, RetagKind)> },
    /// The source holds references or `Box`es that the checks cannot match with the destination's
    /// pointers: the transmute fails as unsupported.
    Unmodeled,
}

/// One retag that Miri performs on a pointer of a value written under the default retag mode: its
/// kind, and the type of the referent it covers if that is not the pointer's own pointee type (a
/// transmute's source type, or the sized source of an unsizing cast, which is the dynamic type
/// Miri retags with), reached through a pointer cast to that type (`Action::CastPtr`).
#[derive(Debug, Clone, Copy)]
struct RetagSite {
    kind: RetagKind,
    pointee: Option<Ty>,
}

/// Where the tag of a pointer comes from.
#[derive(Debug, Clone, PartialEq)]
enum TagValue {
    Const(u8),
    Local(Local),
    /// The tag stored in shadow memory for the pointer at this place in memory.
    Load(Place),
}

/// The enum variants a pointer inside an aggregate is in: an action on it only happens if each
/// place has the variant (its discriminant), as Miri retags only the references of the active
/// variant. The discriminant is the value of `Rvalue::Discriminant` cast to `u128` with `as`
/// (see `discr_as_u128`).
type Guard = Vec<(Place, u128)>;

/// The value `discr` has once cast to `u128` with `as`, which is how `guard_operand` compares
/// it: sign-extended from the width of its type if that type is signed. `Discr::val` holds the
/// bits truncated to that width (`-1i8` is `0xFF`), while the cast of a signed discriminant
/// sign-extends it, so comparing the two directly never matches a negative discriminant.
fn discr_as_u128(discr: &Discr) -> u128 {
    match discr.ty.kind() {
        TyKind::RigidTy(RigidTy::Int(int_ty)) => {
            let shift = 128 - 8 * int_ty.num_bytes() as u32;
            (((discr.val << shift) as i128) >> shift) as u128
        }
        TyKind::RigidTy(RigidTy::Uint(_)) => discr.val,
        kind => unreachable!("enum discriminant of a non-integer type {kind:?}"),
    }
}

/// How a call names its callee in the library's call buffer (`aliasing_push_call`).
#[derive(Debug, Clone)]
enum CallKey {
    /// The identifier of a function (`instance_id`), or of a trait method called through `dyn`
    /// (`method_id`).
    Id(u64),
    /// A ghost local holding the address of the function that a function pointer points to
    /// (`Action::FnAddr`), with `sig`, the key of the pointer type's signature (`fn_sig_key`).
    /// The callee names itself by its own address and signature (`own_addr`, `own_sig`).
    Addr { local: Local, sig: u64 },
}

/// A part of a root pointer's pointee that a loop uses (`loop_roots`): the projections after the
/// pointer's dereference, each a field or a constant index into an array, and whether the loop
/// may write it.
#[derive(Debug, Clone, PartialEq)]
struct RootPart {
    projection: Vec<ProjectionElem>,
    is_write: bool,
}

/// A tag root of a loop (`Action::LoopRoots`): the tag, whether the loop may write through it, a
/// pointer that has it if one is known, whether every use of the tag is exact, and the parts of
/// the pointee those uses are at, if known.
type LoopRootTag = (TagValue, bool, Option<Place>, bool, Option<Vec<RootPart>>);

/// Where the bytes of a retagged reference's referent that are inside an `UnsafeCell` are, which
/// decides both the bytes that creating a shared reference reads and the new tag's permission
/// there.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Cells {
    /// Bit `i` is byte `i` of the referent, which has no cell past its first 64 bytes.
    Mask(u64),
    /// From the referent's type (`cell_layout`): cells past its first 64 bytes, in a slice (up to
    /// its length, from the reference's metadata), or in a single-variant enum. The
    /// instrumentation finds whether the tracked byte is in one from its index in the referent
    /// (`AliasingCellIndex`).
    Runs(Vec<CellRun>),
    /// The referent is a trait object: whether the tracked byte is in a cell depends on the type
    /// its vtable names, which the vtables Kani builds answer (`AliasingDynCells`). For any other
    /// vtable, creating the reference is unsupported where it covers the tracked byte, as for an
    /// unknown referent (`UnmodeledRetag`), and the reference gets the unknown tag.
    Dyn,
}

impl Cells {
    /// Whether no byte is inside a cell for sure: the mask without cells.
    fn is_none(&self) -> bool {
        *self == Cells::Mask(0)
    }
}

/// One piece of instrumentation for an instruction.
#[derive(Debug, Clone)]
enum Action {
    /// Check and record an access to `place` through `tag`.
    Access { place: Place, tag: TagValue, is_write: bool, guard: Guard },
    /// Check and record an access to `count` values of type `elem` at `ptr`, as memory
    /// intrinsics do.
    AccessCount { ptr: Operand, tag: TagValue, count: Operand, elem: Ty, is_write: bool },
    /// Check that the atomic load of an `elem` at `ptr`, which needs writable memory, is not of
    /// read-only memory (`atomic_load_writable`). No event: the load's access is `AccessCount`'s.
    AtomicLoadWritable { ptr: Operand, elem: Ty },
    /// Check and record an access to the bytes at `ptr`, as many as the value of `count` plus
    /// one: what `strlen` reads, once it returned.
    AccessStrlen { ptr: Operand, tag: TagValue, count: Place },
    /// Check and record an access to the `size` bytes at offset `offset` of `place` through
    /// `tag`: the tag of an enum, which reading or setting its discriminant accesses.
    AccessBytes { place: Place, offset: u64, size: u64, tag: TagValue, is_write: bool },
    /// Record that the pointer `ptr`, tagged `tag`, was exposed (in its own allocation).
    Expose { tag: TagValue, ptr: Operand },
    /// The storage of `local`, which may be exposed, ends in a loop. Miri gives each start of
    /// its storage a new allocation, with no exposed tags, but Kani keeps one object for the
    /// local of every iteration (see the codegen of `StorageLive`), so the exposures of this
    /// allocation, or of pointers to it that outlive it, would count for the next one. Record an
    /// exposure of a pointer to it with the unknown tag: accesses to it through pointers created
    /// from integers then fail as unsupported (`ACCESS_UNKNOWN_EXPOSED`) instead of being allowed
    /// by the exposure of another allocation.
    StorageEnd { local: Local },
    /// Deallocate `size` bytes at `ptr`, tagged `tag`.
    Dealloc { ptr: Operand, tag: TagValue, size: Operand },
    /// A construct the checks do not support: fail if reached.
    Unsupported { msg: String },
    /// A function contract replaces the call that runs this body: fail as unsupported, and stop
    /// the execution, unless a specification is being evaluated (see `aliasing_replaced_call`).
    ReplacedCall,
    /// A construct the checks do not support, in the enum variants of `guard`: fail, and stop
    /// the execution, if reached with every place of `guard` in its variant.
    UnsupportedIf { guard: Guard, msg: String },
    /// Set `dest`, a raw pointer to `pointee`, to the address (and metadata) of the pointer at
    /// `ptr`: the referent of a retag at another type than the pointer's (`RetagSite::pointee`).
    CastPtr { dest: Local, ptr: Place, pointee: Ty },
    /// Set a tag local.
    SetTag { tag_local: Local, value: TagValue },
    /// Set several tag locals at once: all values are read before any is written.
    SetTags { assignments: Vec<(Local, TagValue)> },
    /// Create a reference through a pointer tagged `parent`; protected for a function's
    /// reference arguments.
    NewBorrow {
        tag_local: Local,
        place: Place,
        parent: TagValue,
        cells: Cells,
        is_shared: bool,
        is_protected: bool,
        is_strong: bool,
        guard: Guard,
    },
    /// The read that creating a shared reference to `place` performs, except at the bytes inside
    /// an `UnsafeCell` (`cells`).
    ReadOutsideCells { place: Place, tag: TagValue, cells: Cells, guard: Guard },
    /// A shared reference to `place` is created, whose referent's `UnsafeCell` bytes are
    /// unknown: unsupported if it covers the tracked byte (see `reborrow`).
    UnmodeledRetag { place: Place, guard: Guard },
    /// The protector of the argument tagged by `tag_local` ends.
    EndProtector { tag_local: Local },
    /// The protector of the place passed in place that `tag_local` tags ends, where the call
    /// returns (see `in_place_protections`), and the tag stops being protected. The same ends the
    /// protector of an argument's retag at the caller's type (`caller_type_retags`).
    EndInPlaceProtector { tag_local: Local },
    /// Reborrow the dropped place and pass the new tag to the drop glue `callee`.
    DropRetag { place: Place, parent: TagValue, callee: u64 },
    /// The value at `place` in memory was just written: forget the tags stored in its bytes.
    ClearTags { place: Place },
    /// The pointer at `place` in memory was just written: store its tag, if every place of
    /// `guard` has its variant. `outlives_frame` if the memory may outlive the function, so that
    /// the tag must outlive it too.
    StoreTag { place: Place, tag: TagValue, guard: Guard, outlives_frame: bool },
    /// The ungated mode's escape bit: the pointer at `place` was just stored in memory, or is
    /// about to be converted into a union value (if every place of `guard` has its variant). If
    /// it points into the tracked object, the bit is set (`watched_fp_escape`). `frame`: the
    /// store's place is a local of this function, which dies with its frame (a footprint stub's
    /// return forgets what its own frames stored, `Action::FpEscapeRestore`). `meta`: the place is
    /// a `dyn` pointer, whose metadata word is checked too.
    FpEscape { place: Place, guard: Guard, frame: bool, meta: bool },
    /// The ungated mode's placement check of a word of a footprint stub's argument that may carry
    /// a pointer's provenance that `Action::FpArg` does not count: word `word` at `place` (a
    /// function pointer's, or the metadata of a `dyn` pointer), if every place of `guard` has its
    /// variant (`watched_fp_arg_word`).
    FpArgWord { place: Place, word: u64, guard: Guard },
    /// A footprint stub's havoc of the `modifies` target at `ptr` (`watched_fp_havoc`).
    FpHavoc { ptr: Operand },
    /// A pointer of a stubbed call whose pointee the footprint's proof covered with values of its
    /// type only: the placement is unknown unless the pointee holds one (`watched_fp_arg_valid`).
    FpArgValid { ptr: Place },
    /// The range of an item of a stubbed call's footprint (elements `lo..hi` of `elem_ty`, `unit`
    /// 1, or bytes `lo..hi`, `unit` 2, from `ptr`) where the footprint's proof covered it with
    /// values of the elements' type only: the placement is not covered unless each element it
    /// touches holds one (`watched_fp_range_valid`).
    FpRangeValid { ptr: Place, pointee: Ty, elem_ty: Ty, lo: Operand, hi: Operand, unit: u8 },
    /// The same for a range whose elements' values the checks cannot tell (`ValueCheck::Unknown`):
    /// the placement is not covered (`watched_fp_range_unknown`).
    FpRangeUnknown,
    /// The value of the argument `local` of a stubbed call, which the footprint's proof covered
    /// with values of its type only: the placement is unknown unless it holds one (as
    /// `FpArgValid`, through the argument's address).
    FpArgValueValid { local: Local },
    /// The length of the slice reference at `ptr`, an argument's pointer, whose elements have
    /// `elem` bytes: the placement is unknown unless its pointee fits in `isize::MAX` bytes, as
    /// a reference's must (`watched_fp_len_valid`).
    FpArgLenValid { ptr: Place, elem: u64 },
    /// The return of the function whose footprint the unit proves: its result must be a value of
    /// its type, which its stubs' havoc stands for (`watched_fp_result_valid`).
    FpResultValid,
    /// The same for a value whose pointers the paths cannot list: the bit is set.
    FpEscapeUnknown { frame: bool },
    /// The ungated mode's escape bit where bytes are copied from `ptr` without their type: the
    /// bit is set where `ptr` is in a global whose initial data points into the tracked object
    /// (`watched_fp_escape_idata`).
    FpEscapeIdata { ptr: Operand },
    /// The same for a read of `place`, behind a pointer, of a value that holds a union, whose
    /// copy keeps the bytes of the union, pointers included.
    FpEscapeIdataPlace { place: Place },
    /// The return of a footprint stub (its replacement closure): the escape bit goes back to its
    /// value at the call (`Action::FpEscapeAtCall`), with what the stub's specifications and keeps
    /// stored since (`watched_fp_escape_restore`). The rest was stored by the frames of the
    /// replaced function and of its contract's closures and helpers, which end with the call.
    FpEscapeRestore,
    /// The ungated mode's escape bit where a footprint stub's keep stores a kept pointer, which
    /// outlives the stub (`watched_fp_escape_keep`).
    FpEscapeKeep { place: Place },
    /// The call of a function that a footprint stub replaces, before the function's own stores
    /// (its arguments whose address is taken, the closures of its contract): the escape bit as
    /// the caller left it, which the gate checks (`watched_fp_escape_at_call`).
    FpEscapeAtCall,
    /// Memory at `ptr` is written without tags: forget every tag stored in its object.
    ForgetTags { ptr: Operand },
    /// Read the tags stored in the first words of the `count` values of type `elem` at `ptr` into
    /// `tags_local` (`aliasing_read_tags`), before a copy or a `realloc` overwrites them.
    ReadTags { ptr: Operand, count: Operand, elem: Ty, tags_local: Local },
    /// Store the tags that `ReadTags` read in the words at `dst` (`aliasing_write_tags`), after a
    /// copy of the `count` values of type `elem` at `src` (`from_copy`), or after a `realloc` that
    /// moved the first `count` bytes of a block to `dst` (`elem` is `u8`; `src` is not used).
    WriteTags {
        src: Operand,
        dst: Operand,
        count: Operand,
        elem: Ty,
        tags_local: Local,
        from_copy: bool,
    },
    /// Memory may be written without instrumentation: forget every stored tag.
    ForgetAll,
    /// The call that registers a loop's contract, after which CBMC havocs what the loop may
    /// write: `ForgetAll`, unless the loop's roots name every object it may write, which
    /// `Instrumenter::run` puts in its place (`ForgetObjects`).
    ForgetContract,
    /// Forget the tags stored in each object that the pointers in `ptrs` point into, each local
    /// in `objects`, and each global allocation in `globals`; then every stored tag if one of
    /// those objects holds a place of `kept`, the places in memory whose stored tags are written
    /// roots of the loop (see `loop_roots`).
    ForgetObjects {
        ptrs: Vec<Place>,
        objects: Vec<Place>,
        globals: Vec<MirConst>,
        kept: Vec<Place>,
    },
    /// Where a loop with a contract starts, or where the binding of its `#[kani::loop_modifies]`
    /// clause is built: copy each pointer to a ghost local (`*const u8`), for the loop's
    /// `ForgetObjects`. CBMC computes the write set it havocs there, and its havoc may change the
    /// pointers themselves (a write to one field of a struct havocs the struct).
    SaveLoopPtrs { saves: Vec<(Local, Operand)> },
    /// The storage of `local`, whose address is taken and whose value starts with a large union
    /// (`starts_with_large_union`), starts: record its object (`aliasing_union_object`).
    UnionObject { local: Local },
    /// A specification starts (`enter`) or ends: see `aliasing_spec`.
    Spec { enter: bool },
    /// The tag of a pointer that the generated pointer harness made (`footprint_gen`): `arg_tag`
    /// if it is the argument it kept, `buf_tag` if it points into the buffer `buf`.
    FpGenTag {
        tag_local: Local,
        result: Operand,
        buf: Operand,
        arg_tag: TagValue,
        buf_tag: TagValue,
    },
    /// At the entry of a body that brackets contract clauses: record the depth of specification
    /// mode in `depth` (`aliasing_spec_depth`).
    SpecDepth { depth: Local },
    /// Where that body returns: specification mode is back at the depth of its entry, or the
    /// call fails as unsupported (a bracket that never ended would keep the checks off).
    SpecBalance { depth: Local },
    /// A loop with a contract starts: record the state in the ghost local `snapshot`.
    LoopEntry { snapshot: Local },
    /// An iteration of a loop with a contract starts: the state is any one that iterations can
    /// reach from `snapshot` (see `aliasing_loop_head`). The roots, the writers' ancestors, the
    /// tags writes may be local to and the tags accesses at the tracked byte may be local to that
    /// it used go to `common`, a 4-tuple. `outer` is the `common` of the innermost loop with a
    /// contract around this one in the body, whose last mask bounds this loop's.
    LoopHead { snapshot: Local, common: Local, outer: Option<Local> },
    /// An iteration of a loop with a contract ends: check that the roots in `common` kept their
    /// permissions in `snapshot`, that the writers' ancestors valid there still are, that the
    /// tags no write is local to that were Reserved there are Reserved or Disabled, and that the
    /// protected tags no access at the tracked byte is local to that were not initialized there
    /// are not, which the state at the head assumes (`aliasing_loop_latch`).
    LoopLatch { snapshot: Local, common: Local },
    /// The watched-tag monitor's `usable` clause (only with `KANI_ALIASING_LOOP_USABLE=1`, see
    /// `loop_usable_enabled`) for the pointer tagged by `tag_local`, which the loop does not
    /// reassign and which code after the loop accesses (a write if `is_write`): if the access was
    /// allowed where the loop started (`snapshot`), it is allowed at the head (assumed, `check`
    /// false) and where each iteration ends (checked, `check` true). A failed check is reported
    /// as the undefined behavior the access after the loop would have: the permissions that make
    /// it fail never come back, so the access fails if it runs once the loop exits, but the
    /// loop's exit may not reach it, which makes the report a false alarm. The clause replaces,
    /// at the head, the states in which the access is no longer allowed but that no iteration
    /// reaches.
    LoopUsable { snapshot: Local, tag_local: Local, is_write: bool, check: bool },
    /// The roots of a loop, for `LoopHead`: the tags it accesses memory through descendants of,
    /// which it does not change, the locals it accesses directly, and the global allocations
    /// (statics, constants) that the functions it runs access directly, given by constant
    /// pointers to them; each with whether the loop may write through it (`globals_write` for
    /// all globals), and for a tag, a pointer that has it if one is known, whether every use
    /// of the tag is exact, and, if those uses are at known parts of the pointee, those parts
    /// (`loop_roots`). `all` if they are unknown. `carried`: the tag locals of the pointers the
    /// loop carries (with footprints), whose roots count at every byte of their objects, never
    /// only at their pointees' or at parts of them: the roots of such a loop are evaluated where it
    /// starts (`FpLoopSetMasks`), and a carried pointer may point elsewhere in its iterations.
    LoopRoots {
        all: bool,
        tags: Vec<LoopRootTag>,
        objects: Vec<(Place, bool)>,
        globals: Vec<MirConst>,
        globals_write: bool,
        carried: Vec<Local>,
    },
    /// A pointer tagged with the exposed tag is created.
    NoteExposed,
    /// Record the argument tags of a call.
    PushCall { callee: CallKey, tags: Vec<TagValue> },
    /// Store in `local` the address of the function that the function pointer `func` points
    /// to, as an integer, to name the callee of a call through it.
    FnAddr { local: Local, func: Operand },
    /// Record the tag of the returned pointer, and drop the tags of this call. `fresh` holds,
    /// for each returned pointer, whether its tag may be one the function created (see
    /// `RetFresh`); empty if not computed.
    Return { tags: Vec<TagValue>, fresh: Vec<Local> },
    /// Record in `fresh[i]` whether `tags[i]`, the tag of the `i`-th pointer the function is about
    /// to return, may be one the function created (at least its frame count, below `MAX_TAGS`).
    /// Inserted on each edge into the return block, where the tags still have the values of the
    /// path they come from (see `aliasing_return`).
    RetFresh { fresh: Vec<Local>, tags: Vec<TagValue> },
    /// The reference tagged `tag_local`, which a call just consumed, is unreachable unless the
    /// callee kept it: drop it if it is the last tag.
    DropTag { tag_local: Local },
    /// Retrieve the tag of the pointer returned by a call.
    /// `targets` lists, for each tag local, which pointer of the returned value it receives.
    TakeRets { callee: CallKey, targets: Vec<(usize, Local)> },
    /// An item of a footprint (`kani::internal::footprint_item`): an access through the pointer at
    /// `ptr`, tagged `tag`, whose pointee has type `pointee`, over its whole pointee (`unit` 0),
    /// elements `lo..hi` of `elem` bytes (`unit` 1) or bytes `lo..hi` (`unit` 2). In the proof's
    /// simulation (`phase` 0), for the stub's placement check (`phase` 1, with the source's
    /// protection `prot`, its pointee's `UnsafeCell` bytes `cell_mask`, whether that is `Freeze`,
    /// its size `psize` and alignment `align`; see `watched_fp_place`), or as the stub's access
    /// (`phase` 2).
    FpItem {
        phase: u8,
        ptr: Place,
        pointee: Ty,
        tag: TagValue,
        lo: Operand,
        hi: Operand,
        elem: u64,
        unit: u8,
        is_write: bool,
        prot: u8,
        cell_mask: u64,
        freeze: bool,
        psize: u64,
        align: u64,
        /// Which of the footprint's distinct sources the item goes through.
        source: u8,
        /// The source is a raw pointer argument of the function's own, which the generated
        /// pointer harness places. Any other unprotected source (a field of an argument, a static,
        /// an argument of another type) voids the placement check's exception for that harness.
        generated: bool,
        /// The source is a static (`static PATH`, bit 0 of the item's flags): the stub's extent
        /// check does not count its range (`watched_fp_extent_item`'s `counted`).
        static_source: bool,
    },
    /// A step of a footprint without a source (`kani::internal::footprint_mark`).
    FpMark { phase: u8 },
    /// The start of a footprint stub, at its entry (`AliasingPass::transform`): before anything
    /// its clauses do, wherever its mark (mark 3) is.
    FpStubStart,
    /// The source of keep `keep` of the proof's footprint, tagged `tag`, at the snapshot
    /// (`kani::internal::footprint_keep_source`).
    FpKeepSrc { tag: TagValue, keep: u8 },
    /// A `where` clause of keep `keep`: permission `perm` at the range `lo..hi` (`unit`, `elem`
    /// as for `FpItem`) of the source pointer `ptr`, in the proof or in a stub (`stub`).
    FpKeepWhere {
        ptr: Place,
        pointee: Ty,
        lo: Operand,
        hi: Operand,
        elem: u64,
        unit: u8,
        perm: u8,
        keep: u8,
        stub: bool,
    },
    /// The pointer at `ptr`, tagged `tag`, that keep `keep` keeps at the end of the proof's
    /// body, of kind `kind`, with the `as` permission `perm`, the `UnsafeCell` bytes
    /// `cell_mask` of its pointee `pointee` (`freeze` if none), and the keep `other` of a
    /// `same(ret...)` (`kani::internal::footprint_kept`).
    FpKept {
        tag: TagValue,
        ptr: Place,
        pointee: Ty,
        keep: u8,
        kind: u8,
        perm: u8,
        cell_mask: u64,
        freeze: bool,
        other: u8,
    },
    /// Keep `keep` of a stub: the pointer at `ptr` gets the tag the keep gives from the source's
    /// tag `src` (`kani::internal::footprint_keep_stub`), in shadow memory.
    FpKeep {
        src: TagValue,
        ptr: Place,
        pointee: Ty,
        keep: u8,
        kind: u8,
        perm: u8,
        cell_mask: u64,
        freeze: bool,
        other: u8,
    },
    /// A call through a function pointer or `dyn` (`drop` false), or a drop that may drop a trait
    /// object (`drop`), whose drop is called through its vtable: undecided in the proof of a
    /// footprint (the harness chose the callee, and other callers may pass others).
    FpIndirect { drop: bool },
    /// An allocation of `size` bytes at `ptr` (no tag of the proof's caller is above it).
    FpAlloc { ptr: Operand, size: Operand },
    /// The allocation of `local`, of `size` bytes (no tag of the proof's caller is above it).
    FpAllocLocal { local: Local, size: u64 },
    /// A cover before (`returned` false) or after (`returned` true) a call that a footprint stub
    /// replaces, at `site`: the driver fails the harness if an execution reaches the call and none
    /// returns from it, since the stub's postcondition then makes every later check vacuous.
    FpCover { returned: bool, site: String },
    /// The start of the placement check of a call that a footprint stub replaces (the ungated
    /// mode, `-Z aliasing-footprints-ungated`), in the replaced function's body.
    FpArgsBegin,
    /// One pointer of the arguments of that call, with its tag: whether it points into the
    /// tracked object, where, and whether the generated pointer harness generates it. `ptr` is
    /// `None` for a pointer the check cannot find, which makes the placement uncovered.
    FpArg { tag: TagValue, ptr: Option<Place>, generated: bool, align: u64 },
    /// The end of the placement check: the call's placement is one the proof of the footprint
    /// covered, with the window of its generated pointer harnesses (0 if none).
    FpArgsEnd { window: u64 },
    /// Assume mode on or off, around the entry retags and the protector ends of the function whose
    /// footprint the unit proves.
    FpAssume { on: bool },
    /// The start of the check, at the top-level call of the function whose footprint the unit
    /// proves, that each pointer of its arguments is alone in its allocation, at its start, and
    /// that the allocation ends where the pointee or the footprint's last range in it ends.
    FpSepBegin,
    /// One pointer of those arguments (`None` for one the check cannot find, which fails it).
    FpSep { ptr: Option<Place> },
    /// The end of that check: a cover that some execution satisfies it
    /// (`kani_metadata::FOOTPRINT_PROOF_SEPARATE_COVER_PREFIX`).
    FpSepEnd,
    /// The top-level return of that function: a cover that some execution reaches it
    /// (`kani_metadata::FOOTPRINT_PROOF_RETURN_COVER_PREFIX`).
    FpProofReturned,
    /// The return of that function.
    FpLeave,
    /// With footprints: the pointers a loop with a contract carries (`LoopCarried`), at
    /// `at`, with the loop's snapshot.
    FpLoop { at: FpLoopAt, snapshot: Local, carried: LoopCarried },
    /// With footprints, where a loop that carries pointers starts, after its roots were
    /// evaluated with the tags its pointers have there (`LoopRoots`): those roots, into the
    /// 4-tuple `common`, which every head of the loop uses (`FpLoopSetMasks`). Roots evaluated at
    /// each head with the tags it chose for the carried pointers would differ from one head to the
    /// next, and the check where an iteration ends (`LoopLatch`) only establishes what a head with
    /// the same roots assumes.
    FpLoopMasks { common: Local },
    /// At the head of a loop that carries pointers, instead of `LoopRoots`: the roots recorded
    /// where the loop started, in the 4-tuple `common`, for `LoopHead`.
    FpLoopSetMasks { common: Local },
    /// Where a loop whose invariant, the closure in `closure`, calls a predicate of
    /// `kani::alias` starts, the induction's base case: evaluate the invariant, checking the
    /// predicates as clauses, and record in the loop's state `state` whether it and they hold
    /// there (`watched_fp_inv_entry`). The loop contract's own evaluations see every predicate
    /// as true (see `watched_fp_inv_begin`).
    FpInvariantEntry { closure: Local, state: Local },
    /// At the end of the head of such a loop (the induction hypothesis), after the checks' havoc:
    /// evaluate the invariant again, assuming its clauses, after an iteration ended (the loop
    /// contract's iteration from an arbitrary head state, or the next one of a loop that CBMC
    /// unwinds), and in the first one if they held where the loop started (`watched_fp_inv_head`).
    FpInvariantAssume { closure: Local, state: Local },
    /// Where an iteration of such a loop ends, last (the induction step): evaluate the invariant,
    /// checking its clauses there, and after the first iteration report them where the loop
    /// started (`watched_fp_inv_latch`).
    FpInvariantLatch { closure: Local, state: Local },
    /// The clause of a carried pointer that is a root of the loop, tagged by `tag_local` (and
    /// pointed to by `ptr`, if known), with the roots `masks` recorded where the loop started: its
    /// accesses are ones those roots allow. Its tag is above every borrow that only the loop's own
    /// accesses reach, and if the loop may write through it (`is_write`), above every borrow that
    /// only sees local writes, and its writes are local only to borrows that the roots let become
    /// active. Assumed at the head, checked where each iteration ends (`check`), failing as
    /// undecided.
    FpLoopConsistent {
        snapshot: Local,
        masks: Local,
        tag_local: Local,
        ptr: Option<Place>,
        is_write: bool,
        check: bool,
        /// Whether every use of the root is exact: the flag the same element of the roots has,
        /// which narrows what its writes may activate in the roots and in the clause alike.
        exact: bool,
    },
    /// Where the binding of a loop modifies clause is built: record each target in its ghost
    /// local, as a byte pointer, for the head, which then forgets only the targets' tags.
    FpBindTargets { capture: Vec<(Local, FpTarget)> },
    /// The local `local` (whose address is taken) may be written without instrumentation:
    /// forget the tags stored in it.
    ForgetLocal { local: Local },
    /// One of a footprint stub's or proof's ghost flags (`Instrumenter::fp_gate_ran`) is `value`.
    FpSetFlag { local: Local, value: bool },
    /// A return of a footprint stub or proof: fail as unsupported, with `msg`, and stop the
    /// execution, unless every flag in `flags` is set.
    FpReturnCheck { flags: Vec<Local>, msg: &'static str },
    /// Recursion: the mode `mode` of a call of the proof's target was just picked
    /// (`kani::internal::contract_check_mode`). The top-level call (status 1) must start the check
    /// (`SIMPLE_CHECK`), whose closure runs the proof, and an inner call (status 2) must be a
    /// re-entry that the target's stub replaces (`REPLACE`): any other mode fails closed, and
    /// stops the execution. The modes by which Kani's contract instrumentation fails a call
    /// (`SECOND_CHECK`, `UNENFORCED_CHECK`) fail with their own messages, before the others, since
    /// the instrumentation's own check of them comes after this one.
    FpReentry { mode: Place },
}

struct Instrumenter<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    pass: &'a AliasingPass,
    /// The ghost tag local of every pointer-typed local, and of every pointer-typed field of an
    /// aggregate local, whose address is not taken.
    tags: HashMap<PathKey, Local>,
    /// Locals whose address is taken, so that direct accesses to them go through the root tag.
    address_taken: HashSet<Local>,
    /// The other locals whose direct accesses go through the root tag at the instruction being
    /// instrumented: those that a drop which may run code outside the standard library may have
    /// leaked a pointer to (`drop_reached_at_blocks`).
    drop_reached: HashSet<Local>,
    /// The locals of `address_taken` whose value starts with a large union
    /// (`starts_with_large_union`).
    union_locals: HashSet<Local>,
    /// Locals whose pointers have their tags in shadow memory rather than in tag locals: those
    /// whose address is taken, and those holding pointers in arrays.
    in_memory: HashSet<Local>,
    /// Identifier of the instrumented function, for passing tags across calls.
    own_id: u64,
    /// Identifier of the trait method the instrumented function implements, if any, for calls
    /// through `dyn` (0 otherwise).
    own_method: u64,
    /// The instrumented function, if a function pointer can point to it: its address then names
    /// it for calls through function pointers (`own_addr`).
    own_fn_ptr_target: Option<Instance>,
    /// If the instrumented function is the one a closure coerced to a function pointer runs
    /// (`closure_fn_ptr_target`): the closure's type and the function pointer type it coerces to,
    /// whose address and signature name it for calls through function pointers.
    own_closure_fn_ptr: Option<(Ty, Ty)>,
    /// If the body is the modifies wrapper of a function's contract, the places that hold a shared
    /// reference to a whole argument of the function (`arg_capture_places`): the roots of its loops
    /// read through them as through the argument's own local.
    arg_captures: ArgCaptures,
    /// How the callers of the instrumented function list its argument tags.
    arg_layout: ArgLayout,
    /// Ghost local holding the number of tags in use when the function started, if the
    /// function may create tags (it creates references or calls functions).
    frame_count: Option<Local>,
    /// Ghost locals holding the tags of the protected retags of the arguments, in order.
    protector_tags: Vec<Local>,
    /// Ghost `bool` locals: whether the tag of each pointer the function returns may be one it
    /// created, computed on the edges into the return block (`Action::RetFresh`).
    ret_fresh: Vec<Local>,
    /// Compiler temporaries assigned a reference once and moved into a call once, and used nowhere
    /// else: their tag cannot be reached through them after the call.
    dead_after_call: HashSet<Local>,
    /// References whose tag can be dropped when their storage ends (`dead_at_storage_dead`).
    dead_at_storage_dead: HashSet<Local>,
    /// References created only to be passed to a call whose callee retags them with a protector
    /// where it starts, with nothing between that could change their permission: they get the
    /// tag of the pointer they are created through (`pass_through_reborrows`). Each with the place
    /// it is created through, which the roots of a loop see as a reborrow's (`loop_roots`).
    pass_through: HashMap<Local, Place>,
    /// Whether no execution of the function writes or frees memory (`ReadOnlyCheck`) and its
    /// result holds no pointer: its entry retags then only read the arguments' referents, as the
    /// parameters' types give them (not the `UnsafeCell` bytes of a shared reference), with no new
    /// tag and no protector (see `run`). Only for functions that are not shims or closure bodies,
    /// whose callers pass exactly the parameters' types, with the watched-tag monitor.
    read_only_entry: bool,
    /// The locals of loop invariants (`loop_invariant_locals`), which are not instrumented.
    spec_locals: HashSet<Local>,
    /// The bindings of loop modifies clauses (`loop_modifies_bindings`), whose values are not
    /// retagged.
    modifies_bindings: HashSet<Local>,
    /// The temporaries that carry the targets of loop modifies clauses into their bindings
    /// (`loop_modifies_temps`), whose values are not retagged either.
    modifies_temps: HashSet<Local>,
    /// The locals whose address only the bindings of loop modifies clauses take
    /// (`release_spec_addresses`): CBMC havocs them at the heads of loops.
    binding_targets: HashSet<Local>,
    /// For `loop_forget`: for each binding of a loop modifies clause, the ghost locals that hold
    /// the clause's targets as byte pointers, each with the target (`Action::FpBindTargets`); and
    /// for each loop with such a clause, by its register function, those ghost locals.
    binding_capture: HashMap<Local, Vec<(Local, FpTarget)>>,
    loop_targets: HashMap<Instance, Vec<Local>>,
    /// Compiler temporaries whose tags no other pointer holds (`owned_tag_locals`).
    owned_temps: HashSet<Local>,
    /// Whether no other pointer holds the tags of the returned value where the function returns
    /// (`owned_tag_locals`).
    ret_owned: bool,
    /// The locals of the original body, for the types of the places it uses.
    locals: Vec<rustc_public::mir::LocalDecl>,
    /// The tag locals that may hold the tag of a pointer created from an integer
    /// (`EXPOSED_TAG`), for the watched-tag monitor's hint (`Instrumenter::may_wild`); `None`
    /// until `run` computes them, which makes every tag local such a tag.
    may_exposed: Option<HashSet<Local>>,
    /// While the function's entry retags are inserted, their tag locals: they still hold the
    /// caller's tags, which may be `EXPOSED_TAG` even where `may_exposed` says the retag's
    /// result never is.
    entry_parents: HashSet<Local>,
    /// Footprint contracts in this body (`FpContext`).
    fp: FpContext,
    /// For the function whose footprint the unit proves: the ghost local with the status of its
    /// call (`watched_fp_enter`: 1 for the top-level call).
    fp_status: Option<Local>,
    /// For the same function: Kani's contract instrumentation picks the mode of each call
    /// (`kani::internal::contract_check_mode`), after which inner calls are checked
    /// (`Action::FpReentry`).
    fp_reentry: bool,
    /// For the same function: whether this call has each pointer of its arguments alone in its
    /// allocation (`Action::FpSepEnd`), for the cover at its return.
    fp_sep: Option<Local>,
    /// For the same function: whether this call's pointers are all the harness's own, none in
    /// the generated pointer harness's buffer (`Action::FpSepEnd`), for the cover at its return
    /// that the separate case must not satisfy.
    fp_sep_own: Option<Local>,
    /// For a body that brackets contract clauses: the depth of specification mode at its entry
    /// (`Action::SpecDepth`).
    spec_depth: Option<Local>,
    /// For a footprint stub (a body with mark 3): ghost flags that its gate and the end of its keeps
    /// (mark 13) set, and for a footprint proof's check closure (a body with mark 0): one that its
    /// end check (mark 2) sets. Every return of the body checks them (`Action::FpReturnCheck`): a
    /// body that left before its checks, by a way out of a contract clause that the macros do not
    /// close, would fail nothing.
    fp_gate_ran: Option<Local>,
    fp_keeps_ran: Option<Local>,
    fp_end_ran: Option<Local>,
    /// The instantiation of this body, as the covers of footprint contracts name it.
    instance_id: String,
    /// The body is the harness of a footprint proof: it starts with the cover that kani-driver
    /// pairs with the one of the proof's end check (`kani_metadata::FOOTPRINT_PROOF_HARNESS_COVER`).
    proof_harness: bool,
    /// The body is an automatic harness of the function with a footprint of this name: it fails
    /// closed (`automatic_footprint_target`).
    automatic_footprint: Option<String>,
    /// The name of the instrumented function, for the covers around footprint stubs.
    name: String,
    /// The body starts a footprint stub (the replacement closure that holds the stub's start):
    /// in the ungated mode, it returns with `Action::FpEscapeRestore`.
    stub_start: bool,
    /// The body is a footprint proof's closure whose clauses may have an effect
    /// (`footprint_clause_effects`), or may panic where a panic ends an execution without a
    /// failure (`footprint_clause_may_panic`): it fails closed at its entry, with this message.
    fp_clause_effect: Option<&'static str>,
}

impl<'a, 'tcx> Instrumenter<'a, 'tcx> {
    fn new(
        tcx: TyCtxt<'tcx>,
        body: &MutableBody,
        instance: Instance,
        pass: &'a AliasingPass,
    ) -> Self {
        let mut address_taken = HashSet::new();
        let dead = constant_dead_blocks(body.blocks());
        for (bb, block) in body.blocks().iter().enumerate() {
            if dead.contains(&bb) {
                continue;
            }
            for stmt in &block.statements {
                if let StatementKind::Assign(
                    _,
                    Rvalue::Ref(_, _, place) | Rvalue::AddressOf(_, place),
                ) = &stmt.kind
                    && !place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref))
                {
                    address_taken.insert(place.local);
                }
            }
        }
        // A local that two places passed in place to one call may share is in memory for that
        // call (`in_place_overlapping`), where their protectors see each other's accesses.
        address_taken.extend(in_place_aliased_locals(body));
        let mut instrumenter = Instrumenter {
            tcx,
            pass,
            tags: HashMap::new(),
            in_memory: address_taken.clone(),
            address_taken,
            drop_reached: HashSet::new(),
            union_locals: HashSet::new(),
            own_id: instance_id(instance),
            own_method: implemented_method_id(tcx, instance)
                .or_else(|| dyn_drop_glue_id(tcx, instance))
                .unwrap_or(0),
            own_fn_ptr_target: fn_ptr_target(tcx, body, instance),
            own_closure_fn_ptr: None,
            arg_captures: arg_capture_places(body, whole_argument_captures(tcx, instance)),
            arg_layout: arg_layout(tcx, instance),
            frame_count: None,
            protector_tags: vec![],
            ret_fresh: vec![],
            dead_after_call: HashSet::new(),
            dead_at_storage_dead: HashSet::new(),
            pass_through: HashMap::new(),
            read_only_entry: false,
            spec_locals: HashSet::new(),
            modifies_bindings: HashSet::new(),
            modifies_temps: HashSet::new(),
            binding_targets: HashSet::new(),
            binding_capture: HashMap::new(),
            loop_targets: HashMap::new(),
            owned_temps: HashSet::new(),
            ret_owned: false,
            locals: body.locals().to_vec(),
            may_exposed: None,
            entry_parents: HashSet::new(),
            name: crate::kani_middle::strip_local_crate_prefix(instance.name()),
            fp: FpContext::default(),
            fp_status: None,
            fp_reentry: false,
            fp_sep: None,
            fp_sep_own: None,
            spec_depth: None,
            fp_gate_ran: None,
            fp_keeps_ran: None,
            fp_end_ran: None,
            instance_id: instance_cover_id(instance),
            proof_harness: false,
            automatic_footprint: None,
            stub_start: false,
            fp_clause_effect: None,
        };
        instrumenter.own_closure_fn_ptr = instrumenter.closure_fn_ptr_target(body, instance);
        instrumenter
    }

    /// The closure type and function pointer type, if a function pointer can point to `instance`
    /// as the function that a closure coerced to a function pointer runs (`ClosureFnPointer`, which
    /// Kani resolves with `Instance::resolve_closure` at `FnOnce`): its `FnOnce` shim, or its body
    /// for a closure that is only `FnOnce`. Only a closure without captures coerces. Callers
    /// through the function pointer pass the tags of the pointers of each argument, while the
    /// function takes the arguments as one tuple after the closure: the slots of both lists must
    /// be the same (`flat_paths` gives a pointer nested at the depth limit a path in one and not
    /// in the other), or callers through function pointers do not name it.
    fn closure_fn_ptr_target(&self, body: &MutableBody, instance: Instance) -> Option<(Ty, Ty)> {
        let closure_ty = match instance.kind {
            InstanceKind::Shim => instance.args().0.first().and_then(|arg| arg.ty()).copied()?,
            InstanceKind::Item => instance.ty(),
            _ => return None,
        };
        let TyKind::RigidTy(RigidTy::Closure(def, args)) = closure_ty.kind() else { return None };
        if Instance::resolve_closure(def, &args, ClosureKind::FnOnce).ok()? != instance {
            return None;
        }
        let internal = rustc_internal::internal(self.tcx, closure_ty);
        let rustc_middle::ty::TyKind::Closure(_, internal_args) = internal.kind() else {
            return None;
        };
        let closure_args = internal_args.as_closure();
        if !closure_args.upvar_tys().is_empty() {
            return None;
        }
        let sig = self.tcx.signature_unclosure(closure_args.sig(), rustc_hir::Safety::Safe);
        let fn_ptr_ty = rustc_internal::stable(rustc_middle::ty::Ty::new_fn_ptr(self.tcx, sig));
        // The callee's slots: the closure's, then those of its tuple of arguments.
        let slots = self.arg_slots(body);
        let mut callee: Vec<(PathKey, usize)> = slots.into_iter().collect();
        callee.sort_by_key(|(_, index)| *index);
        let callee: Vec<PathKey> = callee.into_iter().map(|(key, _)| key).collect();
        // The callers' slots: the pointers of each argument of the function pointer type, in the
        // order of the tuple's fields, as the callee names its tuple's (local and field).
        let TyKind::RigidTy(RigidTy::FnPtr(fn_sig)) = fn_ptr_ty.kind() else { return None };
        let inputs = fn_sig.skip_binder().inputs().to_vec();
        let tuple_local = match self.arg_layout {
            ArgLayout::Locals => 2,
            ArgLayout::Tupled | ArgLayout::EnvOnly => return None,
        };
        if body.arg_count() != 2 || !self.flat_paths(body.locals()[1].ty).is_empty() {
            return None;
        }
        let mut caller: Vec<PathKey> = vec![];
        for (field, input) in inputs.iter().enumerate() {
            for path in self.flat_paths(*input) {
                let mut full = vec![PathElem::Field(field)];
                full.extend(path);
                caller.push((tuple_local, full));
            }
        }
        let n = MAX_ARG_TAGS.min(caller.len().max(callee.len()));
        let prefix = |list: &[PathKey]| list.iter().take(n).cloned().collect::<Vec<_>>();
        (prefix(&caller) == prefix(&callee) && caller.len() == callee.len())
            .then_some((closure_ty, fn_ptr_ty))
    }

    fn run(mut self, body: &mut MutableBody, is_harness: bool) {
        let span = body.blocks()[0].terminator.source_info.span;
        let loop_effects = loop_contract_effects(self.tcx, body);
        let loop_panic_cut =
            self.pass.panic_not_failure.filter(|_| loop_contract_present(self.tcx, body));
        self.proof_harness = is_harness && self.fp.proof_unit;
        // A body that brackets contract clauses (`enter_contract_clause_guard`, which only the
        // contract macros may call) must leave specification mode as it found it: a bracket
        // whose guard is never dropped would keep the checks off after the clause.
        let brackets = body.blocks().iter().any(|block| match &block.terminator.kind {
            TerminatorKind::Call { func, .. } => fn_def(body, func).is_some_and(|(def, _)| {
                KaniFunction::try_from(def)
                    == Ok(KaniFunction::Model(KaniModel::EnterContractClauseGuard))
            }),
            _ => false,
        });
        if brackets {
            self.spec_depth =
                Some(body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Mut));
        }
        if self.fp.target {
            self.fp_status =
                Some(body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Mut));
            self.fp_sep = Some(body.new_local(Ty::bool_ty(), span, Mutability::Mut));
            self.fp_sep_own = Some(body.new_local(Ty::bool_ty(), span, Mutability::Mut));
            self.fp_reentry = body.blocks().iter().any(|block| match &block.terminator.kind {
                TerminatorKind::Call { func, .. } => direct_callee(body, func).is_some_and(|f| {
                    KaniFunction::try_from(f)
                        == Ok(KaniFunction::Model(KaniModel::ContractCheckMode))
                }),
                _ => false,
            });
        }
        // A footprint stub's or proof's own closure: by the marks it holds (Kani's hooks).
        if self.fp.enabled {
            let phases: HashSet<u128> = body
                .blocks()
                .iter()
                .filter_map(|block| match &block.terminator.kind {
                    TerminatorKind::Call { func, args, .. }
                        if direct_callee(body, func).is_some_and(|instance| {
                            KaniFunction::try_from(instance)
                                == Ok(KaniFunction::Model(KaniModel::FootprintMark))
                        }) =>
                    {
                        args.first().and_then(const_uint)
                    }
                    _ => None,
                })
                .collect();
            if phases.contains(&3) {
                self.fp_gate_ran = Some(body.new_local(Ty::bool_ty(), span, Mutability::Mut));
                self.fp_keeps_ran = Some(body.new_local(Ty::bool_ty(), span, Mutability::Mut));
            }
            if phases.contains(&0) {
                self.fp_end_ran = Some(body.new_local(Ty::bool_ty(), span, Mutability::Mut));
            }
        }
        self.union_locals = self
            .address_taken
            .iter()
            .copied()
            .filter(|local| self.starts_with_large_union(body.locals()[*local].ty))
            .collect();
        // A local whose address is taken can be written through that address, which its tag
        // locals would not see: the pointers it holds have unknown tags.
        let mut paths = vec![];
        for (local, decl) in body.locals().iter().enumerate() {
            if self.address_taken.contains(&local) {
                continue;
            }
            let mut local_paths = vec![];
            self.pointer_paths(
                decl.ty,
                vec![],
                MAX_PATH_DEPTH,
                MAX_PATHS_PER_LOCAL,
                &mut local_paths,
                &mut vec![],
            );
            if local_paths.iter().flatten().any(|elem| matches!(elem, PathElem::Index(_))) {
                self.in_memory.insert(local);
                continue;
            }
            paths.extend(local_paths.into_iter().map(|path| (local, path)));
        }
        for key in paths {
            let tag_local = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Mut);
            self.tags.insert(key, tag_local);
        }
        (self.owned_temps, self.ret_owned) = self.owned_tag_locals(body);
        // The pointers in arguments whose address is taken get their tags in locals at entry,
        // which are then stored in shadow memory.
        let mut entry_tags: HashMap<PathKey, Local> = HashMap::new();
        for local in 1..=body.arg_count() {
            if !self.in_memory.contains(&local) || !self.is_sized(body.locals()[local].ty) {
                continue;
            }
            for path in self.flat_paths(body.locals()[local].ty) {
                let tag_local = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Mut);
                entry_tags.insert((local, path), tag_local);
            }
        }
        let arg_tag_local = |tags: &HashMap<PathKey, Local>, key: &PathKey| {
            tags.get(key).or_else(|| entry_tags.get(key)).copied()
        };
        // The slot of each pointer in the arguments, which tag loading and entry retagging both
        // use: the caller passes the tag of slot `index` if `index < MAX_ARG_TAGS`.
        let arg_slots = self.arg_slots(body);
        let caller_tag_slot =
            |key: &PathKey| arg_slots.get(key).copied().filter(|index| *index < MAX_ARG_TAGS);
        // The pointers in the arguments that are retagged with a protector when the function
        // starts: references and `Box`es, inside aggregates too. Miri retags and protects every
        // one of them, so a retag the checks cannot perform fails as unsupported (in the enum
        // variants the pointer is in): one whose tag the caller does not pass (past
        // `MAX_ARG_TAGS`, or with no slot in a closure body), and one in a part of the argument
        // the tracked paths leave out (past `MAX_PATH_DEPTH` or `MAX_PATHS_PER_LOCAL`). Without
        // its protector, a write through another pointer while the function runs would go
        // unchecked.
        let mut entry_retags = vec![];
        let mut entry_unsupported: Vec<Guard> = vec![];
        for local in 1..=body.arg_count() {
            let ty = body.locals()[local].ty;
            let mut paths = vec![];
            let mut cut = vec![];
            self.pointer_paths(
                ty,
                vec![],
                MAX_PATH_DEPTH,
                MAX_PATHS_PER_LOCAL,
                &mut paths,
                &mut cut,
            );
            let tracked: HashSet<Vec<PathElem>> = paths.iter().cloned().collect();
            for path in paths {
                let Some(kind) = self.retag_kind(ty, &path) else { continue };
                let key = (local, path);
                let tag_local = arg_tag_local(&self.tags, &key);
                match (self.path_place(local, ty, &key.1), tag_local) {
                    (Some((place, guard)), Some(tag_local)) if caller_tag_slot(&key).is_some() => {
                        let protector =
                            body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Mut);
                        entry_retags.push((place, guard, kind, tag_local, protector));
                    }
                    (Some((_, guard)), _) => entry_unsupported.push(guard),
                    (None, _) => entry_unsupported.push(vec![]),
                }
            }
            let mut seen = HashSet::new();
            for root in cut {
                self.untracked_retags(
                    &Place::from(local),
                    ty,
                    &root,
                    &tracked,
                    &mut seen,
                    &mut entry_unsupported,
                );
            }
        }
        // The contract machinery of a function with a footprint passes its arguments' tags on
        // unchanged (`FpContext::transparent`).
        if self.fp.transparent {
            entry_retags.clear();
            entry_unsupported.clear();
        }
        // A function that only reads and returns no pointer gets no entry tags and no protectors
        // (`read_only_entry`): see where the entry retags are inserted.
        self.protector_tags = if self.read_only_entry {
            vec![]
        } else {
            entry_retags.iter().map(|(.., protector)| *protector).collect()
        };
        // The copy of the returned value into the caller's place retags it (`return_retags`).
        let may_create_tags = !entry_retags.is_empty()
            || self.may_hold_retag(body.locals()[0].ty, MAX_RETAG_SEARCH_DEPTH)
            || body.blocks().iter().any(|block| {
                // A drop creates the tag of the reference it passes to the drop glue.
                matches!(
                    block.terminator.kind,
                    TerminatorKind::Call { .. } | TerminatorKind::Drop { .. }
                ) || block
                    .statements
                    .iter()
                    .any(|stmt| matches!(stmt.kind, StatementKind::Assign(_, Rvalue::Ref(..))))
            });
        // The watched-tag monitor drops no tag: it ignores the frame count and the freshness of
        // returned tags (`watched_aliasing_frame_enter` returns 0, `watched_aliasing_return`
        // takes both as `_`), so neither is computed for it. A function that returns no pointer
        // then calls no return model: its callers read returned tags only for the pointers they
        // receive. Its protectors still end at each return (`Action::EndProtector`), which does
        // not depend on the frame count.
        if may_create_tags && !self.pass.watched {
            self.frame_count =
                Some(body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not));
        }

        // Only a reference that gets a tag of its own can be dropped after the call.
        let fresh: HashSet<Local> = body
            .blocks()
            .iter()
            .flat_map(|block| &block.statements)
            .filter_map(|stmt| match &stmt.kind {
                StatementKind::Assign(lhs, Rvalue::Ref(_, kind, place))
                    if lhs.projection.is_empty() && self.ref_creates_tag(body, kind, place) =>
                {
                    Some(lhs.local)
                }
                _ => None,
            })
            .collect();
        // A reborrow that creates no tag (`ref_copies_parent_tag`) gives its destination the tag
        // of the reference it goes through, so that reference's tag is still held once its own
        // storage ends, and dropping it would let the next reference reuse the number. Miri never
        // reuses tags; keeping one only costs capacity, which fails closed.
        let shared_tag: HashSet<Local> = body
            .blocks()
            .iter()
            .flat_map(|block| &block.statements)
            .filter_map(|stmt| match &stmt.kind {
                StatementKind::Assign(_, Rvalue::Ref(_, kind, place))
                    if self.ref_copies_parent_tag(kind, place.ty(body.locals()).unwrap()) =>
                {
                    Some(place.local)
                }
                _ => None,
            })
            .collect();
        self.dead_after_call.retain(|local| fresh.contains(local) && !shared_tag.contains(local));
        self.dead_at_storage_dead.retain(|local| {
            fresh.contains(local)
                && !self.address_taken.contains(local)
                && !shared_tag.contains(local)
        });
        let parents;
        (self.pass_through, parents) = self.pass_through_reborrows(body);
        // They hold the tag of the reference they are created through, which therefore is not
        // dropped where that reference dies either (as for `shared_tag`).
        for local in self.pass_through.keys().chain(&parents) {
            self.dead_after_call.remove(local);
            self.dead_at_storage_dead.remove(local);
            self.owned_temps.remove(local);
        }

        // Collect the instrumentation of the original instructions, then insert it from the last
        // instruction to the first so that earlier positions stay valid.
        body.split_entry_block();
        let mut work = vec![];
        // The return block is where the program paths of the function meet. A returned tag that
        // differs between them (the root tag on one, the unknown tag on another) is then an
        // if-then-else for symbolic execution, and so would be the number of tags that
        // `aliasing_return` keeps, although no path keeps any. Whether each returned tag may be
        // one the function created is computed instead on each edge into the return block, where
        // it is still the constant of its path, and passed to `aliasing_return`, which checks it.
        // Only for return blocks that do not write the returned value.
        //
        // The retags of the returned value (`return_retags`) come before, on the same edges, so
        // that what is computed is whether the tags they create may be the function's; in the
        // other return blocks they come where the block returns, before its protectors end.
        let return_retags = self.return_retags(body);
        let mut retagged_on_edges: HashSet<usize> = HashSet::new();
        let ret_paths = self.flat_paths(body.locals()[0].ty).len().min(MAX_RET_TAGS);
        if self.frame_count.is_some() && ret_paths > 0 {
            let returns: Vec<usize> = body
                .blocks()
                .iter()
                .enumerate()
                .filter(|(_, block)| {
                    matches!(block.terminator.kind, TerminatorKind::Return)
                        && block.statements.iter().all(|stmt| {
                            matches!(
                                stmt.kind,
                                StatementKind::StorageLive(_)
                                    | StatementKind::StorageDead(_)
                                    | StatementKind::Nop
                            )
                        })
                })
                .map(|(bb, _)| bb)
                .collect();
            if !returns.is_empty() {
                self.ret_fresh = (0..ret_paths)
                    .map(|_| body.new_local(Ty::bool_ty(), span, Mutability::Mut))
                    .collect();
                let tags: Vec<_> = self
                    .flat_paths(body.locals()[0].ty)
                    .into_iter()
                    .take(MAX_RET_TAGS)
                    .map(|path| self.place_ptr_tag(&Place::from(0), &path))
                    .collect();
                for ret in returns {
                    retagged_on_edges.insert(ret);
                    for edge in body.split_edges_to(ret) {
                        let mut actions = return_retags.clone();
                        actions.push(Action::RetFresh {
                            fresh: self.ret_fresh.clone(),
                            tags: tags.clone(),
                        });
                        work.push((SourceInstruction::Terminator { bb: edge }, actions, vec![]));
                    }
                }
            }
        }
        let mut heads: Vec<(usize, Vec<Action>)> = vec![];
        // (head block, snapshot local, tag resets, blocks of the loop)
        let mut loops: Vec<LoopInfo> = vec![];
        // The closure of each loop's invariant, with the stores of the tags of the pointers it
        // captures, which its `kani::alias` predicates read, by the loop's snapshot.
        let mut invariants: HashMap<Local, (Local, Local, Vec<Action>)> = HashMap::new();
        let mut entries: Vec<usize> = vec![];
        let mut entry_snapshots: Vec<(usize, Local, Option<LoopCarried>)> = vec![];
        let blocks = body.blocks().to_vec();
        self.prepare_loop_targets(body);
        // The locals a pointer may reach where each call runs (`in_place_protections`).
        let reached_at_calls = reached_locals_at_calls(&blocks);
        let no_locals = HashSet::new();
        let drop_reached_at = self.drop_reached_at_blocks(body, &blocks);
        // The locals a pointer can point to: those whose address is taken, and those dropped
        // in place, whose drop glue gets a pointer to them. If the storage of one ends in a
        // loop, the next iteration's local is a new allocation for Miri but the same object
        // for CBMC (see `Action::StorageEnd`).
        let mut pointed_to = self.address_taken.clone();
        for block in &blocks {
            if let TerminatorKind::Drop { place, .. } = &block.terminator.kind
                && !place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref))
            {
                pointed_to.insert(place.local);
            }
        }
        let mut in_cycle: HashMap<usize, bool> = HashMap::new();
        for (bb, block) in blocks.iter().enumerate() {
            self.drop_reached = drop_reached_at[bb].clone();
            for (idx, stmt) in block.statements.iter().enumerate() {
                let (mut before, mut after) = self.statement_actions(body, &stmt.kind);
                // The binding of a loop modifies clause: its targets, for what the head forgets.
                if let StatementKind::Assign(lhs, _) = &stmt.kind
                    && lhs.projection.is_empty()
                    && let Some(capture) = self.binding_capture.get(&lhs.local)
                {
                    before.push(Action::FpBindTargets { capture: capture.clone() });
                }
                if let StatementKind::StorageDead(local) = &stmt.kind
                    && pointed_to.contains(local)
                    && !self.spec_locals.contains(local)
                    && *in_cycle
                        .entry(bb)
                        .or_insert_with(|| strongly_connected(&blocks, bb).contains(&bb))
                {
                    before.push(Action::StorageEnd { local: *local });
                }
                // In the proof of a footprint, new memory has no tag of the caller above it: any
                // new local a pointer can point to, including those only their drop glue reaches.
                if self.fp.proof_unit
                    && let StatementKind::StorageLive(local) = &stmt.kind
                    && pointed_to.contains(local)
                    && let Some(action) = self.fp_alloc_local(body, *local)
                {
                    after.push(action);
                }
                if !before.is_empty() || !after.is_empty() {
                    work.push((SourceInstruction::Statement { idx, bb }, before, after));
                }
                // The local's next storage is a new allocation, which no leaked pointer reaches.
                if let StatementKind::StorageLive(local) | StatementKind::StorageDead(local) =
                    &stmt.kind
                {
                    self.drop_reached.remove(local);
                }
            }
            let (mut before, mut after) = self.terminator_actions(
                body,
                &block.terminator.kind,
                block.terminator.source_info.span,
                reached_at_calls.get(&bb).unwrap_or(&no_locals),
            );
            // Recursion: in the function whose footprint the unit proves, the mode of each call
            // (`kani::internal::contract_check_mode`), right after it is picked.
            if self.fp_status.is_some()
                && let TerminatorKind::Call { func, destination, .. } = &block.terminator.kind
                && direct_callee(body, func).is_some_and(|callee| {
                    KaniFunction::try_from(callee)
                        == Ok(KaniFunction::Model(KaniModel::ContractCheckMode))
                })
            {
                after.push(Action::FpReentry { mode: destination.clone() });
            }
            // A direct call of a function that a footprint stub replaces in this unit: covers
            // before and after it (`Action::FpCover`).
            if let TerminatorKind::Call { func, .. } = &block.terminator.kind
                && let Some(callee) = direct_callee(body, func)
                && self.pass.footprints.as_ref().is_some_and(|footprints| {
                    footprints
                        .stubbed
                        .contains(&rustc_internal::internal(self.tcx, callee.def.def_id()))
                })
            {
                let site = format!(
                    "of `{}` in `{}` (block {bb})",
                    crate::kani_middle::strip_local_crate_prefix(callee.name()),
                    self.name
                );
                before.insert(0, Action::FpCover { returned: false, site: site.clone() });
                after.insert(0, Action::FpCover { returned: true, site });
            }
            // The retags of the returned value, before the protectors end (`return_retags`).
            if matches!(block.terminator.kind, TerminatorKind::Return)
                && !retagged_on_edges.contains(&bb)
            {
                before.splice(0..0, return_retags.iter().cloned());
            }
            // `untracked_deref` (a hook) records no returned tags: its result gets the tags of
            // the place it copies (see `terminator_actions`), which taking returned tags would
            // overwrite.
            if let TerminatorKind::Call { func, .. } = &block.terminator.kind
                && direct_callee(body, func).is_some_and(|instance| {
                    KaniFunction::try_from(instance)
                        == Ok(KaniFunction::Hook(KaniHook::UntrackedDeref))
                })
            {
                after.retain(|action| !matches!(action, Action::TakeRets { .. }));
            }
            if let TerminatorKind::Call { func, args, target: Some(head), .. } =
                &block.terminator.kind
                && self.is_loop_contract_register(body, func)
            {
                // Kani puts the loop contract on the jump from this call to the loop head, which
                // must stay the loop's back edge: nothing may run between them. CBMC havocs what
                // the loop assigns at the head, so the tags stored in memory are forgotten there,
                // after the havoc, instead of after the call. The call itself only evaluates the
                // invariant, a specification: nothing is checked or recorded for it.
                //
                // The loop contract transformation, which runs before this pass, made this block
                // the loop's latch. The blocks that enter the loop at `head` from outside record
                // the state where the loop starts. Each iteration then starts at `head` from any state that
                // iterations can reach from it (`aliasing_loop_head`), with the tags of the
                // pointers that the loop writes unknown: CBMC havocs them with the loop's write
                // set, and a havocked tag could be the tag of any other reference.
                let snapshot = self.new_snapshot(body);
                let u64_ty = Ty::unsigned_ty(UintTy::U64);
                let common = body.new_local(
                    Ty::new_tuple(&[u64_ty, u64_ty, u64_ty, u64_ty]),
                    span,
                    Mutability::Mut,
                );
                let in_loop = natural_loop(&blocks, *head);
                // The head assumes what the check at this latch establishes, so every iteration
                // must end here. The loop contract transformation redirects the loop's jumps and
                // switches to the head here; any other back edge to the head (from a block that
                // only the head leads to, such as a call or a drop that returns to it) fails as
                // unsupported. The edges from blocks the entry reaches without the head enter
                // the loop (an outer loop's blocks enter an inner one: `in_loop` is the natural
                // loop, without them, so they record the inner loop's snapshot).
                let outside = reachable_avoiding(&blocks, *head);
                for (pred, block) in blocks.iter().enumerate() {
                    if pred != bb
                        && in_loop.contains(&pred)
                        && !outside.contains(&pred)
                        && block.terminator.successors().contains(head)
                    {
                        work.push((
                            SourceInstruction::Terminator { bb: pred },
                            vec![Action::Unsupported { msg: MSG_LOOP_BACK_EDGE.to_string() }],
                            vec![],
                        ));
                    }
                }
                let mut written: HashSet<Local> = in_loop
                    .iter()
                    .flat_map(|b| {
                        let block = &blocks[*b];
                        block
                            .statements
                            .iter()
                            .filter_map(|stmt| match &stmt.kind {
                                StatementKind::Assign(place, _) => Some(place),
                                _ => None,
                            })
                            .chain(match &block.terminator.kind {
                                TerminatorKind::Call { destination, .. } => Some(destination),
                                _ => None,
                            })
                            // A write through a pointer does not change the pointer.
                            .filter(|place| {
                                !place.projection.iter().any(|e| matches!(e, ProjectionElem::Deref))
                            })
                            .map(|place| place.local)
                    })
                    .collect();
                // CBMC havocs the targets of the loop modifies clause at the head, those whose
                // address only such a clause takes among them (`release_spec_addresses`).
                written.extend(self.binding_targets.iter().copied());
                for (pred, block) in blocks.iter().enumerate() {
                    if !in_loop.contains(&pred) && block.terminator.successors().contains(head) {
                        entries.push(pred);
                    }
                }
                // With footprints: the pointers that the loop carries get a tag consistent
                // with the head instead of the unknown tag (`Action::FpLoop`).
                let carried =
                    self.loop_carried(body, &blocks, *head, &written, &entries, &pointed_to);
                let carried_tags: HashSet<Local> = carried
                    .iter()
                    .flat_map(|carried| carried.carried.iter().map(|(tag, ..)| *tag))
                    .collect();
                let mut resets: Vec<(Local, TagValue)> = self
                    .tags
                    .iter()
                    .filter(|((local, _), tag)| {
                        written.contains(local) && !carried_tags.contains(*tag)
                    })
                    .map(|(_, tag)| (*tag, TagValue::Const(UNKNOWN_TAG)))
                    .collect();
                resets.sort_by_key(|(tag, _)| *tag);
                entry_snapshots
                    .extend(entries.drain(..).map(|pred| (pred, snapshot, carried.clone())));
                before.clear();
                after.clear();
                // Where the iteration ends, before the invariant is evaluated: the roots that the
                // head assumed only see the loop's own accesses must have kept their permissions.
                before.push(Action::LoopLatch { snapshot, common });
                // The predicates of `kani::alias` in the invariant read the tags of the pointers
                // it captures from where the checks store them, which they do where the loop
                // starts, where each iteration ends (here), and at the head before it is assumed
                // again. Only CBMC's loop contracts check the invariant (`-Z loop-contracts`).
                let mut inv_state = None;
                if self.fp.enabled
                    && self.pass.watched
                    && self.pass.loop_contracts
                    && let Some((closure, registers)) = self.invariant_captures(body, args)
                    && invariant_uses_alias(self.tcx, body, closure)
                {
                    before.extend(registers.clone());
                    let state = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Mut);
                    inv_state = Some(state);
                    invariants.insert(snapshot, (closure, state, registers));
                }
                // The watched-tag monitor's `usable` clauses: for each pointer that the loop does
                // not reassign and that code after the loop accesses, checked where the iteration
                // ends and assumed at the head (see `Action::LoopUsable`).
                let usable = if self.pass.watched && loop_usable_enabled() {
                    self.loop_usable(body, &blocks, &in_loop, &written)
                } else {
                    vec![]
                };
                for (tag_local, is_write) in &usable {
                    before.push(Action::LoopUsable {
                        snapshot,
                        tag_local: *tag_local,
                        is_write: *is_write,
                        check: true,
                    });
                }
                if let Some(carried) = &carried {
                    before.push(Action::FpLoop {
                        at: FpLoopAt::Latch,
                        snapshot,
                        carried: carried.clone(),
                    });
                }
                if let Some((closure, state, _)) = inv_state.and_then(|_| invariants.get(&snapshot))
                {
                    before.push(Action::FpInvariantLatch { closure: *closure, state: *state });
                }
                // What the head forgets of the tags stored in memory: all of them, unless the loop
                // has a modifies clause (then only those in its targets, see `loop_forget`).
                let forget = self.loop_forget(body, func, &written, &pointed_to, &blocks, &in_loop);
                loops.push((
                    *head, bb, snapshot, common, resets, in_loop, usable, carried, forget, written,
                ));
            }
            if !before.is_empty() || !after.is_empty() {
                work.push((SourceInstruction::Terminator { bb }, before, after));
            }
        }
        self.drop_reached.clear();
        // The pointers that have each tag local's tag, for the roots (`loop_roots`).
        let root_ptrs = self.root_pointers(body);
        // The places the references passed through to calls are created through, by the tag
        // locals of the references, for the roots (`loop_roots`).
        let through: HashMap<Local, Place> = self
            .pass_through
            .iter()
            .filter_map(|(local, place)| {
                Some((self.dest_tag(&Place::from(*local))?, place.clone()))
            })
            .collect();
        // The locals that raw borrows of a local's own memory assign, by their tag locals, with the
        // place borrowed, for the roots (`loop_roots`).
        let raw_places = self.raw_borrow_places(body);
        // The locals that index with a constant, for the parts of the roots (`RootParts`).
        let constant_indices = self.constant_index_locals(&blocks, body.arg_count());
        // The pointers each loop saves where it starts, for the objects its head forgets.
        let mut loop_saves: HashMap<Local, Vec<(Local, Place)>> = HashMap::new();
        // The binding of each loop's `#[kani::loop_modifies]` clause, if it has one.
        let loop_heads: Vec<usize> = loops.iter().map(|(head, ..)| *head).collect();
        let clauses = self.loop_modifies_clauses(body, &loop_heads);
        // The innermost loop with a contract around each one, if any: its head's mask of the tags
        // accesses may be local to bounds the inner head's (see `aliasing_loop_head`). Natural
        // loops with different heads are disjoint or nested, so the innermost one around a head
        // is the smallest whose blocks contain it.
        let outer_loops: HashMap<usize, Local> = loops
            .iter()
            .filter_map(|(head, ..)| {
                loops
                    .iter()
                    .filter(|(other, _, _, _, _, in_other, ..)| {
                        other != head && in_other.contains(head)
                    })
                    .min_by_key(|(_, _, _, _, _, in_other, ..)| in_other.len())
                    .map(|(_, _, _, outer, ..)| (*head, *outer))
            })
            .collect();
        // The roots of each loop are known once the instrumentation of all its blocks is.
        let mut next_latches = vec![];
        let mut entry_roots: HashMap<Local, (Action, Local, Vec<Action>)> = HashMap::new();
        for (head, latch, snapshot, common, resets, in_loop, usable, carried, forget, written) in
            loops
        {
            let mut callees = Reach::default();
            // Whether the call (or drop) that ends each block may write through what it is passed.
            let mut call_writes: HashMap<usize, bool> = HashMap::new();
            for bb in &in_loop {
                let reach = self.callee_reach(body, &blocks[*bb]);
                call_writes.insert(*bb, reach.writes_through_args());
                callees.merge(reach);
            }
            let carried_tags: HashSet<Local> = carried
                .iter()
                .flat_map(|carried| carried.carried.iter().map(|(tag, ..)| *tag))
                .collect();
            // With a modifies clause, the head forgets only the targets' tags (see `loop_forget`).
            let loads_kept = (!forget.iter().any(|action| matches!(action, Action::ForgetAll)))
                .then_some(&written);
            // Whether a call of the loop may allocate (see `loop_forget`).
            let allocates = callees.allocates;
            let mutated = mutated_locals(&blocks, &in_loop);
            let (roots, objects_forget) = loop_roots(
                work.iter()
                    .filter(|(source, _, _)| in_loop.contains(&source_block(source)))
                    .map(|(source, before, after)| (source, before, after)),
                callees,
                &call_writes,
                &carried_tags,
                loads_kept,
                &root_ptrs,
                &through,
                &raw_places,
                &mutated,
                &RootParts { locals: &self.locals, indices: &constant_indices },
                &self.arg_captures,
            );
            // What the head forgets of the tags stored in memory. CBMC havocs what the loop may
            // write where it registers the contract, and the shadow memory that holds the stored
            // tags keeps them. With footprints, the head of a loop with a `#[kani::loop_modifies]`
            // clause forgets the clause's targets' objects and the locals the loop assigns
            // (`loop_forget`), the loop's contract failing any other write. Otherwise, in a harness
            // that replaces function bodies (the scan of the functions a loop calls reads the
            // bodies rustc built, and CBMC havocs what the replacements write), and where the
            // loop's calls may allocate (memory in no write set, see `loop_forget`), it forgets
            // every stored tag. Otherwise the head forgets the objects of the written roots, those
            // of their pointers as they are where the loop starts, where CBMC computes the write
            // set, and the locals in memory that the loop changes directly (`mutated_locals`). A
            // local in memory need not have its address taken (one that holds pointers in an array
            // does not), and then its writes are no accesses and make it no root object. A local
            // with a storage marker in the loop is no exception: the loop contract transformation
            // may have copied there the marker of a local declared before the loop, and Kani's
            // `StorageLive` keeps the local's object and value. The head forgets before the
            // iteration's own stores, which keep their tags. A loop with a clause gets CBMC's havoc
            // of its targets, and may write any of them: the head forgets their objects too, by
            // the targets' pointers where the clause's binding is built, right before the loop.
            // This is what covers the loop's writes through pointers it loads from memory (e.g.
            // those of a drop's glue through a pointer the loop copied into the dropped value),
            // which no root names: CBMC lets the loop write only inside the targets. Without a
            // clause, CBMC's check of the write set it infers fails a run whose loop writes such an
            // object. The head forgets every stored tag if a target is not a pointer, or if the
            // body has a clause that cannot be told to be this loop's or another's
            // (`loop_modifies_clauses`).
            let clause = clauses.get(&head).copied();
            let targets = match clause {
                Some((bb, idx)) => self.loop_modifies_targets(body, bb, idx),
                None if self.has_loop_modifies_clause(body) => None,
                None => Some(vec![]),
            };
            let forget: Vec<Action> =
                if !forget.iter().any(|action| matches!(action, Action::ForgetAll)) {
                    forget
                } else if self.pass.replaces_bodies || allocates {
                    vec![Action::ForgetAll]
                } else {
                    match (objects_forget, targets) {
                        (Action::ForgetObjects { ptrs, objects, globals, kept }, Some(targets)) => {
                            let span = body.blocks()[0].terminator.source_info.span;
                            let byte_ptr =
                                Ty::new_ptr(Ty::unsigned_ty(UintTy::U8), Mutability::Not);
                            let saves: Vec<(Local, Place)> = ptrs
                                .into_iter()
                                .map(|ptr| (body.new_local(byte_ptr, span, Mutability::Mut), ptr))
                                .collect();
                            let mut ptrs: Vec<Place> =
                                saves.iter().map(|(ghost, _)| Place::from(*ghost)).collect();
                            loop_saves.insert(snapshot, saves);
                            let target_saves: Vec<(Local, Operand)> = targets
                                .into_iter()
                                .map(|ptr| (body.new_local(byte_ptr, span, Mutability::Mut), ptr))
                                .collect();
                            ptrs.extend(target_saves.iter().map(|(ghost, _)| Place::from(*ghost)));
                            if let Some((bb, idx)) = clause
                                && !target_saves.is_empty()
                            {
                                work.push((
                                    SourceInstruction::Statement { idx, bb },
                                    vec![Action::SaveLoopPtrs { saves: target_saves }],
                                    vec![],
                                ));
                            }
                            let mut objects: Vec<Place> = objects
                                .into_iter()
                                .filter(|place| self.in_memory.contains(&place.local))
                                .collect();
                            let mut changed: Vec<Local> = mutated
                                .iter()
                                .copied()
                                .filter(|local| self.in_memory.contains(local))
                                .collect();
                            changed.sort();
                            for local in changed {
                                let object = Place::from(local);
                                if !objects.contains(&object) {
                                    objects.push(object);
                                }
                            }
                            vec![Action::ForgetObjects { ptrs, objects, globals, kept }]
                        }
                        _ => vec![Action::ForgetAll],
                    }
                };
            for (source, before, after) in work.iter_mut() {
                if in_loop.contains(&source_block(source)) {
                    for actions in [before, after] {
                        if actions.iter().any(|action| matches!(action, Action::ForgetContract)) {
                            *actions = actions
                                .drain(..)
                                .flat_map(|action| match action {
                                    Action::ForgetContract => forget.clone(),
                                    other => vec![other],
                                })
                                .collect();
                        }
                    }
                }
            }
            // With carried pointers, the roots are evaluated once, where the loop starts, with the
            // tags its pointers have there, and every head uses them (`FpLoopSetMasks`): roots
            // evaluated at each head with the tags it chose for the carried pointers would differ
            // from one head to the next, while the check where an iteration ends (`LoopLatch`) only
            // establishes what a head with the same roots assumes. Each carried pointer that is a
            // root then gets the clause that its accesses are ones those roots allow
            // (`FpLoopConsistent`), assumed at the head and checked where the loop starts and where
            // each iteration ends.
            let mut head_consistent = vec![];
            let entry_masks = if carried.is_some() {
                let u64_ty = Ty::unsigned_ty(UintTy::U64);
                let span = body.blocks()[head].terminator.source_info.span;
                let masks = body.new_local(
                    Ty::new_tuple(&[u64_ty, u64_ty, u64_ty, u64_ty]),
                    span,
                    Mutability::Mut,
                );
                let carried_roots: Vec<(Local, bool, Option<Place>, bool)> = match &roots {
                    Action::LoopRoots { tags, .. } => tags
                        .iter()
                        .filter_map(|(tag, is_write, ptr, exact, _)| match tag {
                            TagValue::Local(local) if carried_tags.contains(local) => {
                                Some((*local, *is_write, ptr.clone(), *exact))
                            }
                            _ => None,
                        })
                        .collect(),
                    _ => vec![],
                };
                let consistent = |check: bool| -> Vec<Action> {
                    carried_roots
                        .iter()
                        .map(|(tag_local, is_write, ptr, exact)| Action::FpLoopConsistent {
                            snapshot,
                            masks,
                            tag_local: *tag_local,
                            ptr: ptr.clone(),
                            is_write: *is_write,
                            check,
                            exact: *exact,
                        })
                        .collect()
                };
                next_latches.push((
                    SourceInstruction::Terminator { bb: latch },
                    consistent(true),
                    vec![],
                ));
                head_consistent = consistent(false);
                entry_roots.insert(snapshot, (roots.clone(), masks, consistent(true)));
                Some(masks)
            } else {
                None
            };
            // With carried pointers, their tags are havocked before the head's state, which
            // comes from the roots recorded where the loop started (`FpLoopSetMasks`).
            let mut actions = forget;
            if let Some(carried) = &carried {
                actions.push(Action::FpLoop {
                    at: FpLoopAt::Head,
                    snapshot,
                    carried: carried.clone(),
                });
            }
            // The unit runs a loop head, which sets the loop's label (`alarm_labels`).
            self.pass.alarm_loop_head.set(true);
            match entry_masks {
                Some(masks) => actions.push(Action::FpLoopSetMasks { common: masks }),
                None => actions.push(roots),
            }
            actions.push(Action::LoopHead {
                snapshot,
                common,
                outer: outer_loops.get(&head).copied(),
            });
            if let Some(carried) = carried {
                actions.push(Action::FpLoop { at: FpLoopAt::HeadAfter, snapshot, carried });
            }
            actions.extend(head_consistent);
            actions.push(Action::SetTags { assignments: resets });
            actions.extend(usable.into_iter().map(|(tag_local, is_write)| Action::LoopUsable {
                snapshot,
                tag_local,
                is_write,
                check: false,
            }));
            if let Some((closure, state, registers)) = invariants.get(&snapshot) {
                actions.extend(registers.clone());
                actions.push(Action::FpInvariantAssume { closure: *closure, state: *state });
            }
            heads.push((head, actions));
        }
        work.extend(next_latches);
        for (pred, snapshot, carried) in entry_snapshots {
            let mut actions = vec![Action::LoopEntry { snapshot }];
            if let Some(saves) = loop_saves.get(&snapshot) {
                let saves = saves.iter().map(|(ghost, ptr)| (*ghost, Operand::Copy(ptr.clone())));
                actions.push(Action::SaveLoopPtrs { saves: saves.collect() });
            }
            if let Some(carried) = carried {
                actions.push(Action::FpLoop { at: FpLoopAt::Entry, snapshot, carried });
            }
            // The roots of a loop that carries pointers, evaluated where it starts, for every head,
            // and each carried root's clause checked against them there. The clause holds there when
            // the roots and the clause take the same flags; the head assumes it for the state where
            // the loop starts too (its havoc may keep that state), so a clause that failed there
            // would remove that execution instead of failing the loop.
            if let Some((roots, masks, consistent)) = entry_roots.get(&snapshot) {
                actions.push(roots.clone());
                actions.push(Action::FpLoopMasks { common: *masks });
                actions.extend(consistent.iter().cloned());
            }
            if let Some((closure, state, registers)) = invariants.get(&snapshot) {
                actions.extend(registers.clone());
                actions.push(Action::FpInvariantEntry { closure: *closure, state: *state });
            }
            work.push((SourceInstruction::Terminator { bb: pred }, actions, vec![]));
        }
        for (head, actions) in heads {
            let source = if blocks[head].statements.is_empty() {
                SourceInstruction::Terminator { bb: head }
            } else {
                SourceInstruction::Statement { idx: 0, bb: head }
            };
            work.push((source, actions, vec![]));
        }
        if self.pass.watched {
            // Without entry tags, the arguments' tag locals keep the caller's tags, which may be
            // `EXPOSED_TAG`.
            let retags: &[_] = if self.read_only_entry { &[] } else { &entry_retags };
            self.may_exposed = Some(self.exposed_tag_locals(body, &work, retags));
        }
        // Recursion: a recursive function whose footprint keeps pointers or frees memory fails
        // closed in its proof and at the stubs of its inner calls there (the induction covers
        // neither yet). Its stubs at the calls of other functions are the usual ones with keeps or
        // `frees`, which never pass the gate of the ungated mode (`FpStub::owner_recursive`).
        let keeps_or_frees = self.fp.owner_recursive
            && self.fp.stub.as_ref().is_none_or(|stub| stub.recursion)
            && work.iter().flat_map(|(_, before, after)| before.iter().chain(after)).any(
                |action| {
                    // The keeps' markers (phases 7 and 8) are in every footprint's machinery.
                    matches!(
                        action,
                        Action::FpKeepSrc { .. }
                            | Action::FpKeepWhere { .. }
                            | Action::FpKept { .. }
                            | Action::FpKeep { .. }
                    ) || matches!(action, Action::FpItem { unit: 4, .. })
                },
            );
        // The stub's items of the ungated mode's lifted classes, for the gate's check of their
        // combinations (`fp_combination`).
        if let Some(stub) = self.fp.stub.as_mut() {
            stub.lifted_kinds = fp_lifted_kinds(
                work.iter().flat_map(|(_, before, after)| before.iter().chain(after)),
            );
        }
        // Insert from the last instruction to the first (see above).
        work.sort_by_key(|(source, _, _)| match source {
            SourceInstruction::Statement { idx, bb } => (*bb, *idx),
            SourceInstruction::Terminator { bb } => (*bb, usize::MAX),
        });
        for (mut source, before, after) in work.into_iter().rev() {
            for action in before {
                self.insert(body, action, &mut source, InsertPosition::Before);
            }
            for action in after {
                self.insert(body, action, &mut source, InsertPosition::After);
            }
        }

        // Function entry: the harness sets up the state; every function records the number of
        // tags in use, picks up the tags of its pointer arguments and gives every other pointer
        // local the unknown tag.
        let mut source = SourceInstruction::Terminator { bb: 0 };
        // A function that a footprint stub replaces, in the ungated mode: the escape bit at the
        // call, before anything this function stores (`Action::FpEscapeAtCall`).
        if self.fp.stub_args.is_some() && self.pass.footprints_ungated {
            self.insert(body, Action::FpEscapeAtCall, &mut source, InsertPosition::Before);
        }
        if let Some(depth) = self.spec_depth {
            self.insert(body, Action::SpecDepth { depth }, &mut source, InsertPosition::Before);
        }
        for local in [self.fp_gate_ran, self.fp_keeps_ran, self.fp_end_ran].into_iter().flatten() {
            let action = Action::FpSetFlag { local, value: false };
            self.insert(body, action, &mut source, InsertPosition::Before);
        }
        if keeps_or_frees {
            let msg = MSG_FP_RECURSION_KEEPS.to_string();
            self.insert(body, Action::Unsupported { msg }, &mut source, InsertPosition::Before);
        }
        // A loop whose contract's clauses have an effect fails closed where the function starts,
        // whether or not the loop runs (`loop_contract_effects`).
        if loop_effects {
            let msg = MSG_LOOP_CONTRACT_EFFECT.to_string();
            self.insert(body, Action::Unsupported { msg }, &mut source, InsertPosition::Before);
        }
        // A footprint proof whose clauses may have an effect, or may panic where a panic ends an
        // execution without a failure, fails closed where its closure starts
        // (`footprint_clause_effects`, `footprint_clause_may_panic`).
        if let Some(msg) = self.fp_clause_effect {
            let msg = msg.to_string();
            self.insert(body, Action::Unsupported { msg }, &mut source, InsertPosition::Before);
        }
        // In a unit where a panic may end an execution without a failure, any loop contract: a
        // clause that panics would end the execution and cut the run (`panic_not_failure`).
        if let Some(reason) = loop_panic_cut {
            let msg = reason.loop_contract_message().to_string();
            self.insert(body, Action::Unsupported { msg }, &mut source, InsertPosition::Before);
        }
        if is_harness {
            // Once per execution: a harness that the run calls as a function fails closed here
            // rather than start the checks over (`aliasing_run_start`).
            let start = self.model(KaniModel::AliasingRunStart, vec![]);
            let ret = unit_place(body, span);
            body.insert_call(&start, &mut source, InsertPosition::Before, vec![], ret);
            let init = self.model(KaniModel::AliasingInitialize, vec![]);
            let ret = unit_place(body, span);
            // The watched-tag monitor's version and number of exposure slots (`watched_config`),
            // and its cost options (`watched_opts`).
            let args = if self.pass.watched {
                vec![
                    body.new_uint_operand(watched_config() as u128, UintTy::U8, span),
                    body.new_uint_operand(watched_opts() as u128, UintTy::U32, span),
                ]
            } else {
                vec![]
            };
            body.insert_call(&init, &mut source, InsertPosition::Before, args, ret);
            if self.fp.enabled {
                let init = self.model(KaniModel::WatchedFpInit, vec![]);
                let ret = unit_place(body, span);
                let ungated = bool_operand(self.pass.footprints_ungated, span);
                body.insert_call(&init, &mut source, InsertPosition::Before, vec![ungated], ret);
            }
            // The harness of a footprint proof: kani-driver fails it if no execution reaches the
            // proof's end check (`kani_metadata::FOOTPRINT_PROOF_HARNESS_COVER`).
            if self.proof_harness {
                self.insert_cover(
                    body,
                    bool_operand(true, span),
                    kani_metadata::FOOTPRINT_PROOF_HARNESS_COVER,
                    &mut source,
                    InsertPosition::Before,
                );
            }
            // A proof of a footprint run without `-Z aliasing-footprints` would verify any
            // footprint: it fails closed instead.
            if let Some(target) = &self.pass.footprint_unchecked {
                let msg = format!(
                    "Kani's aliasing checks cannot check this proof: the footprint of `{target}` \
                     is only checked with `-Z aliasing-footprints`, and footprint stubs rely on it"
                );
                self.insert(body, Action::Unsupported { msg }, &mut source, InsertPosition::Before);
            }
            // An automatic harness of a function with a footprint proves no footprint: it fails
            // closed at its start, before anything can cut its executions (a precondition that
            // no input meets would otherwise leave nothing to fail).
            if let Some(target) = &self.automatic_footprint {
                let msg = format!(
                    "Kani's aliasing checks cannot check the footprint of `{target}` in an \
                     automatic harness: prove it with a `#[kani::proof_for_contract]` harness"
                );
                self.insert(body, Action::Unsupported { msg }, &mut source, InsertPosition::Before);
            }
        }
        if let Some(frame_count) = self.frame_count {
            let frame_enter = self.model(KaniModel::AliasingFrameEnter, vec![]);
            body.insert_call(
                &frame_enter,
                &mut source,
                InsertPosition::Before,
                vec![],
                Place::from(frame_count),
            );
        }
        // The locals of `union_locals` without a `StorageLive` (the arguments, and the return
        // place) have their storage from the entry; the others are marked where it starts.
        let mut union_at_entry: Vec<Local> = self
            .union_locals
            .iter()
            .copied()
            .filter(|local| {
                !body.blocks().iter().flat_map(|block| &block.statements).any(
                    |stmt| matches!(stmt.kind, StatementKind::StorageLive(live) if live == *local),
                )
            })
            .collect();
        union_at_entry.sort();
        for local in union_at_entry {
            self.insert(body, Action::UnionObject { local }, &mut source, InsertPosition::Before);
        }
        // The pointers inside the arguments get the tags of their slots.
        let has_pointer_args = arg_slots.values().any(|index| *index < MAX_ARG_TAGS);
        let mut caller_tags = vec![];
        // Whether a pointer of the arguments gets no tag from the caller (past `MAX_ARG_TAGS`): it
        // has the unknown tag, while another pointer that the caller passed from the same
        // variable, with a slot, has the variable's tag. (A part of an argument that the tracked
        // paths leave out is left out of every argument of its type alike.)
        let mut untagged = false;
        for local in 1..=body.arg_count() {
            for path in self.flat_paths(body.locals()[local].ty) {
                let key = (local, path);
                let Some(index) = caller_tag_slot(&key) else {
                    untagged = true;
                    // The caller passes no tag for it: the pointer has the unknown tag (its tag
                    // local would otherwise hold any value).
                    if let Some(tag_local) = arg_tag_local(&self.tags, &key) {
                        self.insert(
                            body,
                            Action::SetTag { tag_local, value: TagValue::Const(UNKNOWN_TAG) },
                            &mut source,
                            InsertPosition::Before,
                        );
                    }
                    continue;
                };
                let Some(tag_local) = arg_tag_local(&self.tags, &key) else { continue };
                let arg_tag = self.model(KaniModel::AliasingArgTag, vec![]);
                let own_addr = self.own_addr(body, &mut source, InsertPosition::Before, span);
                let args = vec![
                    body.new_uint_operand(self.own_id as u128, UintTy::U64, span),
                    body.new_uint_operand(self.own_method as u128, UintTy::U64, span),
                    own_addr,
                    body.new_uint_operand(self.own_sig() as u128, UintTy::U64, span),
                    body.new_uint_operand(index as u128, UintTy::Usize, span),
                ];
                body.insert_call(
                    &arg_tag,
                    &mut source,
                    InsertPosition::Before,
                    args,
                    Place::from(tag_local),
                );
                caller_tags.push(tag_local);
            }
        }
        if has_pointer_args {
            let end_args = self.model(KaniModel::AliasingEndArgs, vec![]);
            let ret = unit_place(body, span);
            body.insert_call(&end_args, &mut source, InsertPosition::Before, vec![], ret);
        }
        // The function whose footprint the unit proves: at its top-level call, the state becomes
        // the most general caller's, and so do its argument tags.
        if let Some(status) = self.fp_status {
            let enter = self.model(KaniModel::WatchedFpEnter, vec![]);
            body.insert_call(
                &enter,
                &mut source,
                InsertPosition::Before,
                vec![],
                Place::from(status),
            );
            // An inner call (status 2) is recursion. Kani's contract instrumentation replaces a
            // re-entry of the same instance by the function's stub, the induction hypothesis
            // (`Action::FpReentry`, after the mode is picked). Without that call to pick the
            // mode, an inner call fails closed here.
            if !self.fp_reentry {
                let two = body.new_uint_operand(2, UintTy::U8, span);
                let not_inner = body.insert_binary_op(
                    BinOp::Ne,
                    Operand::Copy(Place::from(status)),
                    two,
                    &mut source,
                    InsertPosition::Before,
                );
                body.insert_check(
                    &self.pass.unknown_check_type,
                    &mut source,
                    InsertPosition::Before,
                    Some(not_inner),
                    MSG_FP_RECURSION_INNER,
                );
            }
            // The stub soundness proof's havoc of the arguments' tags, which keeps unknown ones
            // unknown (`watched_fp_havoc_tag`), needs the arguments that the caller passes from one
            // variable to be all unknown or all known, as their one tag makes them, unless one of
            // them gets no tag: such a proof fails closed at the top-level call.
            if untagged {
                let one = body.new_uint_operand(1, UintTy::U8, span);
                let not_top = body.insert_binary_op(
                    BinOp::Ne,
                    Operand::Copy(Place::from(status)),
                    one,
                    &mut source,
                    InsertPosition::Before,
                );
                body.insert_check(
                    &self.pass.unknown_check_type,
                    &mut source,
                    InsertPosition::Before,
                    Some(not_top),
                    MSG_FP_UNTAGGED_ARG,
                );
            }
            let havoc = self.model(KaniModel::WatchedFpHavocTag, vec![]);
            for tag_local in caller_tags {
                let args =
                    vec![Operand::Copy(Place::from(status)), Operand::Copy(Place::from(tag_local))];
                body.insert_call(
                    &havoc,
                    &mut source,
                    InsertPosition::Before,
                    args,
                    Place::from(tag_local),
                );
            }
        }
        // In the proof of a footprint: the locals a pointer can point to (whose address is taken,
        // or that are dropped in place) and whose storage is never started are allocated when the
        // function starts (no tag of the caller is above them), the arguments among them too.
        if self.fp.proof_unit {
            let with_storage: HashSet<Local> = body
                .blocks()
                .iter()
                .flat_map(|block| &block.statements)
                .filter_map(|stmt| match stmt.kind {
                    StatementKind::StorageLive(local) => Some(local),
                    _ => None,
                })
                .collect();
            let mut locals: Vec<Local> =
                pointed_to.iter().copied().filter(|local| !with_storage.contains(local)).collect();
            locals.sort();
            for local in locals {
                if let Some(action) = self.fp_alloc_local(body, local) {
                    self.insert(body, action, &mut source, InsertPosition::Before);
                }
            }
        }
        if self.fp_status.is_some() {
            self.insert(body, Action::FpAssume { on: true }, &mut source, InsertPosition::Before);
        }
        for guard in entry_unsupported {
            self.insert(
                body,
                Action::UnsupportedIf { guard, msg: MSG_UNTRACKED_RETAG.to_string() },
                &mut source,
                InsertPosition::Before,
            );
        }
        // The references and `Box`es in the arguments are retagged when the function starts: a
        // read through the caller's tag, then a child that stays protected until the function
        // returns (strongly for references).
        // The retag reads the caller's tag, which may be `EXPOSED_TAG` (`entry_parents`).
        for (place, guard, kind, tag_local, protector) in entry_retags {
            // A function whose executions only read memory and create references, and whose result
            // holds no pointer (`read_only_entry`): the retag keeps only its read, through the
            // caller's tag, and the function's accesses go through that tag. While it runs, every
            // event is a read (a retag reads too), and Tree Borrows reads are idempotent and
            // commute: a child read changes no permission, a foreign read makes Active Frozen
            // (undefined behavior if the Active tag is protected) and a protected Reserved
            // conflicted, and leaves the others as they are. The entry tag's protector would add
            // undefined behavior only at a foreign write to the protected bytes, their
            // deallocation, a write through the tag once conflicted, or a foreign read once the tag
            // is Active: never written, the tag is never Active, and nothing here writes or frees.
            // Its end reads through the tag, which repeats the entry read with only reads between.
            // Through the caller's tag, each access is the same access as through the entry tag for
            // every tag outside the entry tag's subtree, and the entry tag, fresh and never written,
            // would forbid none of them. Nothing derived from the entry tag outlives the call: the
            // result holds no pointer and the function stores none. The read stays, so an
            // invalidated argument is still undefined behavior.
            if self.read_only_entry {
                let mut referent = place.clone();
                referent.projection.push(ProjectionElem::Deref);
                let actions = self.reborrow(
                    body,
                    &referent,
                    TagValue::Local(tag_local),
                    None,
                    kind.is_shared,
                    false,
                    !kind.is_box,
                    guard,
                );
                self.entry_parents.insert(tag_local);
                for action in actions {
                    self.insert(body, action, &mut source, InsertPosition::Before);
                }
                self.entry_parents.clear();
                continue;
            }
            let actions =
                self.retag(body, &place, kind, TagValue::Local(tag_local), tag_local, true, guard);
            self.entry_parents.insert(tag_local);
            for action in actions {
                self.insert(body, action, &mut source, InsertPosition::Before);
            }
            self.entry_parents.clear();
            self.insert(
                body,
                Action::SetTag { tag_local: protector, value: TagValue::Local(tag_local) },
                &mut source,
                InsertPosition::Before,
            );
        }
        if self.fp_status.is_some() {
            self.insert(body, Action::FpAssume { on: false }, &mut source, InsertPosition::Before);
        }
        // The tags of the arguments whose address is taken go to shadow memory.
        let mut entry_tags: Vec<(PathKey, Local)> = entry_tags.into_iter().collect();
        entry_tags.sort();
        for local in 1..=body.arg_count() {
            let tags: Vec<_> = entry_tags
                .iter()
                .filter(|((key_local, _), _)| *key_local == local)
                .map(|((_, path), tag_local)| (path.clone(), TagValue::Local(*tag_local)))
                .collect();
            // An argument whose address is taken reaches memory at the function's entry.
            let ty = body.locals()[local].ty;
            let in_memory = !tags.is_empty() || self.in_memory.contains(&local);
            if !(in_memory && self.stores_value(ty, &tags)) {
                continue;
            }
            let mut actions = vec![];
            self.store_tags(&Place::from(local), ty, tags, &mut actions);
            for action in actions {
                self.insert(body, action, &mut source, InsertPosition::Before);
            }
        }
        // A function that a footprint stub replaces: the placement check of the ungated mode on
        // the pointers of its arguments, and on those stored in their pointees
        // (`stored_pointers`), after their entry retags and once the tags of those whose address
        // is taken are in shadow memory (`Action::FpArg`).
        if let Some(window) = self.fp.stub_args {
            self.insert(body, Action::FpArgsBegin, &mut source, InsertPosition::Before);
            // The generated pointer harness has one buffer: it covers byte by byte the pointee of
            // one raw pointer argument, not of two in separate allocations of the caller. So the
            // window exempts a pointer from the check of its pointee's value (`fp_input_valid`)
            // only where no other argument pointer could be exempt with it.
            let window_ptrs =
                (1..=body.arg_count())
                    .filter(|local| {
                        let ty = body.locals()[*local].ty;
                        generated_pointer(ty)
                            && ty.kind().builtin_deref(true).is_some_and(|deref| {
                                deref.ty.layout().is_ok_and(|layout| {
                                    layout.shape().size.bytes() as u64 <= window
                                }) && value_check(self.tcx, deref.ty, false) != ValueCheck::None
                            })
                    })
                    .count();
            let exempt = if window_ptrs == 1 { window } else { 0 };
            for local in 1..=body.arg_count() {
                let ty = body.locals()[local].ty;
                for path in self.flat_paths(ty) {
                    let tag = self.place_ptr_tag(&Place::from(local), &path);
                    let ptr = self
                        .path_place_from(&Place::from(local), ty, &path)
                        .filter(|(_, guard)| guard.is_empty())
                        .map(|(place, _)| place);
                    let pointee = ptr.as_ref().and_then(|place| {
                        place.ty(body.locals()).ok()?.kind().builtin_deref(true).map(|d| d.ty)
                    });
                    let align = pointee
                        .and_then(|pointee| pointee.layout().ok())
                        .map(|layout| layout.shape().abi_align)
                        .unwrap_or(1);
                    let generated = path.is_empty() && generated_pointer(ty);
                    let ptr = if pointee.is_some() { ptr } else { None };
                    let valid = ptr.as_ref().and_then(|ptr| {
                        self.fp_input_valid(body, ptr, if generated { exempt } else { 0 })
                    });
                    let length =
                        ptr.as_ref().and_then(|ptr| self.fp_len_valid(body, ty, &path, ptr));
                    self.insert(
                        body,
                        Action::FpArg { tag, ptr, generated, align },
                        &mut source,
                        InsertPosition::Before,
                    );
                    for check in valid.into_iter().chain(length) {
                        self.insert(body, check, &mut source, InsertPosition::Before);
                    }
                    // The pointers stored in its pointee, which no harness generates.
                    for stored in self.stored_pointers(body, &Place::from(local), ty, &path) {
                        let action = match stored {
                            Some((tag, ptr, align)) => {
                                if let Some(valid) = self.fp_input_valid(body, &ptr, 0) {
                                    self.insert(body, valid, &mut source, InsertPosition::Before);
                                }
                                Action::FpArg { tag, ptr: Some(ptr), generated: false, align }
                            }
                            None => Action::FpArg {
                                tag: TagValue::Const(UNKNOWN_TAG),
                                ptr: None,
                                generated: false,
                                align: 1,
                            },
                        };
                        self.insert(body, action, &mut source, InsertPosition::Before);
                    }
                }
                // The argument's own value, where it is no pointer (a pointer's is the placement's):
                // the proof's harness covers it with values of its type only, and a caller may
                // pass others, which the body can branch on.
                if let Some(check) = self.fp_value_valid(local, ty) {
                    self.insert(body, check, &mut source, InsertPosition::Before);
                }
                // The words of the argument's value that may carry a pointer's provenance and that
                // `FpArg` does not count: its function pointers, and the metadata of its `dyn`
                // pointers (`Action::FpArgWord`). Only the ungated mode's gate may pass.
                let word_paths =
                    if self.pass.footprints_ungated { self.prov_paths(ty) } else { vec![] };
                for path in word_paths {
                    let (place, guard) = match self.path_place_from(&Place::from(local), ty, &path)
                    {
                        Some(found) => found,
                        None => {
                            self.insert(
                                body,
                                Action::FpArg {
                                    tag: TagValue::Const(UNKNOWN_TAG),
                                    ptr: None,
                                    generated: false,
                                    align: 1,
                                },
                                &mut source,
                                InsertPosition::Before,
                            );
                            continue;
                        }
                    };
                    let leaf = place.ty(body.locals()).ok();
                    let word = match leaf {
                        Some(leaf) if is_fn_ptr(leaf) => Some(0),
                        Some(leaf) if self.is_dyn_wide(leaf) => Some(1),
                        Some(_) => None,
                        None => Some(0),
                    };
                    if let Some(word) = word {
                        self.insert(
                            body,
                            Action::FpArgWord { place, word, guard },
                            &mut source,
                            InsertPosition::Before,
                        );
                    }
                }
                // A value that the paths do not list (in a union, too deep, past the path bound,
                // of a kind the walk does not enter) is not counted: the argument is unknown, and
                // the call stays GATED.
                if !self.flat_paths_complete(ty)
                    || (self.pass.footprints_ungated && !self.prov_complete(ty, false))
                {
                    self.insert(
                        body,
                        Action::FpArg {
                            tag: TagValue::Const(UNKNOWN_TAG),
                            ptr: None,
                            generated: false,
                            align: 1,
                        },
                        &mut source,
                        InsertPosition::Before,
                    );
                }
            }
            self.insert(body, Action::FpArgsEnd { window }, &mut source, InsertPosition::Before);
        }
        // The function whose footprint the unit proves: whether its top-level call has each pointer
        // of its arguments, and each one stored in their pointees (`stored_pointers`), alone in its
        // allocation, at its start, the allocation ending where the pointee or the footprint's last
        // range in it ends, a cover that the ungated mode's record requires (where at most one
        // pointer points into the tracked object, its placement check and its extent check assume
        // the proof had such a call).
        if self.fp_status.is_some() {
            self.insert(body, Action::FpSepBegin, &mut source, InsertPosition::Before);
            for local in 1..=body.arg_count() {
                let ty = body.locals()[local].ty;
                for path in self.flat_paths(ty) {
                    let ptr = self
                        .path_place_from(&Place::from(local), ty, &path)
                        .filter(|(_, guard)| guard.is_empty())
                        .map(|(place, _)| place)
                        .filter(|place| {
                            place
                                .ty(body.locals())
                                .ok()
                                .is_some_and(|ty| ty.kind().builtin_deref(true).is_some())
                        });
                    self.insert(body, Action::FpSep { ptr }, &mut source, InsertPosition::Before);
                    // The pointers stored in its pointee, as in the placement check.
                    for stored in self.stored_pointers(body, &Place::from(local), ty, &path) {
                        let ptr = stored.map(|(_, ptr, _)| ptr);
                        self.insert(
                            body,
                            Action::FpSep { ptr },
                            &mut source,
                            InsertPosition::Before,
                        );
                    }
                }
                // As for the placement check: a pointer the paths do not list makes the call not
                // one with separate arguments.
                if !self.flat_paths_complete(ty) {
                    self.insert(
                        body,
                        Action::FpSep { ptr: None },
                        &mut source,
                        InsertPosition::Before,
                    );
                }
            }
            self.insert(body, Action::FpSepEnd, &mut source, InsertPosition::Before);
        }
        let mut keys: Vec<(PathKey, Local)> =
            self.tags.iter().map(|(key, tag)| (key.clone(), *tag)).collect();
        keys.sort();
        for ((local, _), tag_local) in keys {
            if local == 0 || local > body.arg_count() {
                self.insert(
                    body,
                    Action::SetTag { tag_local, value: TagValue::Const(UNKNOWN_TAG) },
                    &mut source,
                    InsertPosition::Before,
                );
            }
        }
        // Every edge into a return block sets these; `true` (may be created by the function) is
        // what `aliasing_return` assumes without them.
        for fresh in self.ret_fresh.clone() {
            body.assign_to(
                Place::from(fresh),
                Rvalue::Use(bool_operand(true, span), rustc_public::mir::WithRetag::No),
                &mut source,
                InsertPosition::Before,
            );
        }
    }

    /// The allocation of `local` (`Action::FpAlloc`), if it is sized.
    fn fp_alloc_local(&self, body: &MutableBody, local: Local) -> Option<Action> {
        let ty = body.locals()[local].ty;
        if !self.is_sized(ty) {
            return None;
        }
        let size = ty.layout().ok()?.shape().size.bytes() as u64;
        Some(Action::FpAllocLocal { local, size })
    }

    /// The pointer that the operand `holder_ptr` of a footprint hook points to the place of (an
    /// argument, a pointer field of one, a static's pointer, a pointer of the result or a stored
    /// pointer): the pointer itself, or the pointer inside a `Box` or `NonNull`. A place that
    /// holds several pointers (a struct) would silently mean its first one: it fails.
    fn fp_pointer(&self, body: &MutableBody, holder_ptr: &Operand) -> Result<FpPointer, String> {
        let (Operand::Copy(src) | Operand::Move(src)) = holder_ptr else {
            return Err("its source is a constant".to_string());
        };
        let src_ty = src.ty(body.locals()).unwrap();
        let Some(holder_ty) = src_ty.kind().builtin_deref(true).map(|deref| deref.ty) else {
            return Err("its source is not a pointer".to_string());
        };
        let mut holder = src.clone();
        holder.projection.push(ProjectionElem::Deref);
        let suffix = if is_pointer(holder_ty) {
            vec![]
        } else {
            let mut paths = self.flat_paths(holder_ty).into_iter();
            match (paths.next(), paths.next()) {
                (Some(path), None) => path,
                (None, _) => return Err("its source holds no pointer".to_string()),
                (Some(_), Some(_)) => {
                    return Err(
                        "its source holds several pointers; name the pointer field instead"
                            .to_string(),
                    );
                }
            }
        };
        let Some((ptr, guard)) = self.path_place_from(&holder, holder_ty, &suffix) else {
            return Err("it cannot find the pointer of its source".to_string());
        };
        if !guard.is_empty() {
            return Err("its source is a pointer inside an enum".to_string());
        }
        let tag = self.place_ptr_tag(&holder, &suffix);
        let ptr_ty = ptr.ty(body.locals()).unwrap();
        let Some(pointee) = ptr_ty.kind().builtin_deref(true).map(|deref| deref.ty) else {
            return Err("its source is not a pointer".to_string());
        };
        Ok(FpPointer { holder_ty, suffix, ptr, pointee, tag })
    }

    /// The `UnsafeCell` bytes of a kept pointer's pointee `pointee`, and whether it is `Freeze`.
    fn fp_cells(&self, pointee: Ty) -> Result<(u64, bool), String> {
        if !self.is_sized(pointee) {
            return Err("a pointer it keeps has an unsized pointee".to_string());
        }
        let freeze = self.is_freeze(pointee);
        if freeze {
            return Ok((0, true));
        }
        match self.cell_mask(pointee) {
            Some(mask) => Ok((mask, false)),
            None => {
                Err("it cannot find the `UnsafeCell` bytes of the pointee of a pointer it keeps"
                    .to_string())
            }
        }
    }

    /// The actions of a footprint hook (`kani::internal::footprint_item`, `footprint_mark` and
    /// the keeps' `footprint_keep_source`, `footprint_keep_where`, `footprint_kept` and
    /// `footprint_keep_stub`; see `Action::FpItem`, `Action::FpMark`, `Action::FpKeep*`).
    fn footprint_actions(
        &self,
        body: &MutableBody,
        model: KaniModel,
        args: &[Operand],
    ) -> Vec<Action> {
        let unsupported = |msg: &str| {
            vec![Action::Unsupported {
                msg: format!("Kani's aliasing checks cannot check this footprint: {msg}"),
            }]
        };
        match model {
            KaniModel::FootprintMark => {
                let Some(phase) = args.first().and_then(const_uint) else {
                    return unsupported("its step is not a constant");
                };
                return vec![Action::FpMark { phase: phase as u8 }];
            }
            KaniModel::FootprintKeepSource => {
                let Some(keep) = args.get(1).and_then(const_uint) else {
                    return unsupported("its keep is not given by constants");
                };
                return match self.fp_pointer(body, &args[0]) {
                    Ok(pointer) => vec![Action::FpKeepSrc { tag: pointer.tag, keep: keep as u8 }],
                    Err(msg) => unsupported(&msg),
                };
            }
            KaniModel::FootprintKeepWhere => {
                let (Some(unit), Some(perm), Some(keep), Some(stub)) = (
                    const_uint(&args[3]),
                    const_uint(&args[4]),
                    const_uint(&args[5]),
                    const_bool(&args[6]),
                ) else {
                    return unsupported("its `where` clause is not given by constants");
                };
                let pointer = match self.fp_pointer(body, &args[0]) {
                    Ok(pointer) => pointer,
                    Err(msg) => return unsupported(&msg),
                };
                let elem = match self.fp_elem(pointer.pointee, unit as u8) {
                    Ok(elem) => elem,
                    Err(msg) => return unsupported(&msg),
                };
                return vec![Action::FpKeepWhere {
                    ptr: pointer.ptr,
                    pointee: pointer.pointee,
                    lo: args[1].clone(),
                    hi: args[2].clone(),
                    elem,
                    unit: unit as u8,
                    perm: perm as u8,
                    keep: keep as u8,
                    stub,
                }];
            }
            KaniModel::FootprintKept | KaniModel::FootprintKeepStub => {
                let stub = model == KaniModel::FootprintKeepStub;
                let first = if stub { 2 } else { 1 };
                let (Some(keep), Some(kind), Some(perm), Some(other)) = (
                    const_uint(&args[first]),
                    const_uint(&args[first + 1]),
                    const_uint(&args[first + 2]),
                    const_uint(&args[first + 3]),
                ) else {
                    return unsupported("its keep is not given by constants");
                };
                let kept = match self.fp_pointer(body, &args[0]) {
                    Ok(pointer) => pointer,
                    Err(msg) => {
                        return unsupported(&msg.replace("its source", "a pointer it keeps"));
                    }
                };
                let (cell_mask, freeze) = match self.fp_cells(kept.pointee) {
                    Ok(cells) => cells,
                    Err(msg) => return unsupported(&msg),
                };
                let (keep, kind, perm, other) = (keep as u8, kind as u8, perm as u8, other as u8);
                if !stub {
                    return vec![Action::FpKept {
                        tag: kept.tag,
                        ptr: kept.ptr,
                        pointee: kept.pointee,
                        keep,
                        kind,
                        perm,
                        cell_mask,
                        freeze,
                        other,
                    }];
                }
                let src = match self.fp_pointer(body, &args[1]) {
                    Ok(pointer) => pointer.tag,
                    Err(msg) => return unsupported(&msg),
                };
                return vec![Action::FpKeep {
                    src,
                    ptr: kept.ptr,
                    pointee: kept.pointee,
                    keep,
                    kind,
                    perm,
                    cell_mask,
                    freeze,
                    other,
                }];
            }
            _ => {}
        }
        let (Some(phase), Some(unit), Some(is_write), Some(source), Some(flags)) = (
            const_uint(&args[3]),
            const_uint(&args[4]),
            const_bool(&args[5]),
            args.get(6).and_then(const_uint),
            args.get(7).and_then(const_uint),
        ) else {
            return unsupported("its access is not given by constants");
        };
        let pointer = match self.fp_pointer(body, &args[0]) {
            Ok(pointer) => pointer,
            Err(msg) => return unsupported(&msg),
        };
        let FpPointer { holder_ty, suffix, ptr, pointee, tag } = pointer;
        let unit = unit as u8;
        let elem = match self.fp_elem(pointee, unit) {
            Ok(elem) => elem,
            Err(msg) => return unsupported(&msg),
        };
        // `frees`: of a `Box` argument whose drop only deallocates (the stub drops it).
        if unit == 4 {
            let boxed =
                matches!(holder_ty.kind().rigid(), Some(RigidTy::Adt(def, _)) if def.is_box());
            if !boxed {
                return unsupported("its `frees` names a source that is not a `Box`");
            }
            // The stub drops the `Box`: with another allocator, that runs the allocator's code
            // after the value havoc, and the deallocation may not free the object.
            if !rustc_internal::internal(self.tcx, holder_ty).is_box_global(self.tcx) {
                return unsupported(
                    "its `frees` names a `Box` whose allocator is not the global one",
                );
            }
            if !self.is_sized(pointee) || self.needs_drop(pointee) {
                return unsupported(
                    "its `frees` names a `Box` whose contents are unsized or need to be dropped",
                );
            }
        }
        // How the source is protected while the function runs, for the placement check: as its
        // entry retag does, which retags the arguments' own values only. A field of an argument
        // (`s.r`, bit 6 of `flags`) may be reached through a reference, a `Box` or a `Deref` call
        // as well as through the argument's own fields, and a static (bit 0) is no argument: none
        // of them is protected, whatever the type of the pointer it names.
        let own_value = flags & (1 | 64) == 0;
        let sized = self.is_sized(pointee);
        let (psize, align) = if sized {
            pointee.layout().map_or((0, 1), |layout| {
                let shape = layout.shape();
                (shape.size.bytes() as u64, shape.abi_align)
            })
        } else {
            (0, 1)
        };
        let freeze = self.is_freeze(pointee);
        let (prot, cell_mask) = match self.retag_kind(holder_ty, &suffix) {
            _ if !own_value => (0, 0),
            None => (0, 0),
            Some(kind) if kind.is_shared => {
                if freeze {
                    (1, 0)
                } else if let Some(mask) = sized.then(|| self.cell_mask(pointee)).flatten() {
                    (2, mask)
                } else {
                    (0, 0)
                }
            }
            Some(_) => (if self.is_unpin(pointee) { 1 } else { 0 }, 0),
        };
        let generated = own_value && suffix.is_empty() && generated_pointer(holder_ty);
        let valid = (phase == 1)
            .then(|| self.fp_range_valid(&ptr, pointee, &args[1], &args[2], unit))
            .flatten();
        let item = Action::FpItem {
            phase: phase as u8,
            ptr,
            pointee,
            tag,
            lo: args[1].clone(),
            hi: args[2].clone(),
            elem,
            unit,
            is_write,
            prot,
            cell_mask,
            freeze,
            psize,
            align,
            static_source: flags & 1 != 0,
            source: source as u8,
            generated,
        };
        std::iter::once(item).chain(valid).collect()
    }

    /// The check that the elements a range of a stubbed call's footprint touches hold values of
    /// their type (`Action::FpRangeValid`), in the ungated mode, through every source: a range of
    /// elements or bytes (an item of the whole pointee is the pointee's, which the placement
    /// check's lowering checks, `fp_input_valid`) whose elements have invalid byte patterns. The
    /// elements are those of the source's pointee for an array or a slice, else the pointee
    /// itself: past the pointee, the proof's harness put there what it chose, of that type at
    /// best. Where the checks cannot tell the elements' values (`ValueCheck::Unknown`), the
    /// placement is not covered (`Action::FpRangeUnknown`).
    fn fp_range_valid(
        &self,
        ptr: &Place,
        pointee: Ty,
        lo: &Operand,
        hi: &Operand,
        unit: u8,
    ) -> Option<Action> {
        if !self.pass.footprints_ungated || !matches!(unit, 1 | 2) {
            return None;
        }
        let elem_ty = match pointee.kind().rigid() {
            Some(RigidTy::Array(elem, _) | RigidTy::Slice(elem)) => *elem,
            Some(RigidTy::Str) => return None,
            _ => pointee,
        };
        match value_check(self.tcx, elem_ty, false) {
            ValueCheck::None => None,
            ValueCheck::Exact => Some(Action::FpRangeValid {
                ptr: ptr.clone(),
                pointee,
                elem_ty,
                lo: lo.clone(),
                hi: hi.clone(),
                unit,
            }),
            ValueCheck::Unknown => Some(Action::FpRangeUnknown),
        }
    }

    /// The size of the element of a footprint range in `unit`s (see `footprint_item`) over a
    /// source whose pointee is `pointee`: of the pointee, or of its element for arrays and
    /// slices; 0 if it has none.
    fn fp_elem(&self, pointee: Ty, unit: u8) -> Result<u64, String> {
        let elem_ty = match pointee.kind().rigid() {
            Some(RigidTy::Array(elem, _) | RigidTy::Slice(elem)) => *elem,
            Some(RigidTy::Str) => Ty::unsigned_ty(UintTy::U8),
            _ => pointee,
        };
        if !self.is_sized(elem_ty) {
            return if unit == 1 {
                Err("the element of its range has no size".to_string())
            } else {
                Ok(0)
            };
        }
        Ok(elem_ty.layout().map_or(0, |layout| layout.shape().size.bytes() as u64))
    }

    /// Whether `&place` (or `&mut place`) creates a tag of its own, as `statement_actions` and
    /// `reborrow` instrument it, rather than reusing its parent's or the unknown tag.
    fn ref_creates_tag(&self, body: &MutableBody, kind: &BorrowKind, place: &Place) -> bool {
        let ty = place.ty(body.locals()).unwrap();
        if self.ref_copies_parent_tag(kind, ty) {
            return false;
        }
        let is_shared = matches!(kind, BorrowKind::Shared);
        !is_shared || self.cells(ty).is_some()
    }

    /// Whether a borrow of kind `kind` of a place of type `ty` gives its destination the tag of
    /// the pointer the place goes through instead of a new one: a fake borrow, which only the
    /// borrow checker uses, or a mutable reference to a type that is not `Unpin`, which Miri does
    /// not retag.
    fn ref_copies_parent_tag(&self, kind: &BorrowKind, ty: Ty) -> bool {
        matches!(kind, BorrowKind::Fake(_))
            || (!matches!(kind, BorrowKind::Shared) && !self.is_unpin(ty))
    }

    /// The tag to use for an access to `place`, if the access is checked: the tag of the pointer
    /// it goes through, or the root tag for a local whose address is taken.
    fn place_tag(&self, body: &MutableBody, place: &Place) -> Option<TagValue> {
        // The last dereference: before it, the place goes through pointers read from memory.
        let Some(last_deref) =
            place.projection.iter().rposition(|elem| matches!(elem, ProjectionElem::Deref))
        else {
            // No pointer is involved: only a local whose address is taken, or that a drop may
            // have leaked a pointer to, can be aliased.
            let local = place.local;
            return (self.address_taken.contains(&local) || self.drop_reached.contains(&local))
                .then_some(TagValue::Const(ROOT_TAG));
        };
        let pointer =
            Place { local: place.local, projection: place.projection[..last_deref].to_vec() };
        let pointer_ty = pointer.ty(body.locals()).unwrap();
        // The pointer inside a `Box`, which is where its tag is.
        let suffix = if is_pointer(pointer_ty) {
            vec![]
        } else {
            self.flat_paths(pointer_ty).into_iter().next().unwrap_or_default()
        };
        Some(self.place_ptr_tag(&pointer, &suffix))
    }

    /// The tag of the pointer at `key`, if it has a tag local.
    fn key_tag(&self, key: Option<PathKey>) -> TagValue {
        key.and_then(|key| self.tags.get(&key))
            .map_or(TagValue::Const(UNKNOWN_TAG), |tag| TagValue::Local(*tag))
    }

    /// Whether `place` is in memory, where the tags of the pointers it holds are in shadow
    /// memory: it goes through a dereference, or its local's address is taken.
    fn is_memory(&self, place: &Place) -> bool {
        path_key(place).is_none() || self.in_memory.contains(&place.local)
    }

    /// The tag of the pointer at `suffix` inside `place`: its tag local, or what shadow memory
    /// holds for it.
    fn place_ptr_tag(&self, place: &Place, suffix: &[PathElem]) -> TagValue {
        if !self.is_memory(place) {
            return self.key_tag(path_key(place).map(|(local, mut path)| {
                path.extend_from_slice(suffix);
                (local, path)
            }));
        }
        let Ok(ty) = place.ty(&self.locals) else { return TagValue::Const(UNKNOWN_TAG) };
        match self.path_place_from(place, ty, suffix) {
            // The pointer is only read if it is in the active variants of its enums: the program
            // reads it.
            Some((ptr, _)) => TagValue::Load(ptr),
            None => TagValue::Const(UNKNOWN_TAG),
        }
    }

    /// The paths to the pointers inside a value of type `ty`, appended to `prefix`, within
    /// `depth` more levels and `max_paths` paths in `out` (array elements past `max_paths`
    /// included). `cut` receives the paths to the parts of the value these bounds leave out that
    /// may hold a pointer Miri retags.
    fn pointer_paths(
        &self,
        ty: Ty,
        prefix: Vec<PathElem>,
        depth: usize,
        max_paths: usize,
        out: &mut Vec<Vec<PathElem>>,
        cut: &mut Vec<Vec<PathElem>>,
    ) {
        if out.len() >= max_paths || (depth == 0 && !is_pointer(ty)) {
            if self.may_hold_retag(ty, MAX_RETAG_SEARCH_DEPTH) {
                cut.push(prefix);
            }
            return;
        }
        if is_pointer(ty) {
            out.push(prefix);
            return;
        }
        // Only the type of a `Box` with the global allocator says that Miri retags the pointer
        // inside it (`retag_kind`): the types in between hold a raw pointer, for which
        // `may_hold_retag` is false. A depth bound that falls inside such a `Box` would therefore
        // drop its retag silently, so the `Box` is cut as a whole. The walk below still visits its
        // fields, which keeps `out` unchanged. Miri does not retag the pointer of a `Box` with
        // another allocator, and the walk cuts the references in its allocator like those of any
        // other field.
        if self.is_box_global(ty) && depth < BOX_POINTER_DEPTH {
            cut.push(prefix.clone());
        }
        let internal = rustc_internal::internal(self.tcx, ty);
        let typing_env = TypingEnv::fully_monomorphized();
        let normalize = |field_ty: Unnormalized<'tcx, rustc_middle::ty::Ty<'tcx>>| {
            rustc_internal::stable(self.tcx.normalize_erasing_regions(typing_env, field_ty))
        };
        let mut push = |elems: Vec<PathElem>, field_ty: Ty| {
            let mut path = prefix.clone();
            path.extend(elems);
            self.pointer_paths(field_ty, path, depth - 1, max_paths, out, cut);
        };
        match internal.kind() {
            rustc_middle::ty::TyKind::Tuple(tys) => {
                for (index, field_ty) in tys.iter().enumerate() {
                    push(vec![PathElem::Field(index)], normalize(Unnormalized::new(field_ty)));
                }
            }
            rustc_middle::ty::TyKind::Adt(def, _) if def.is_union() => {
                if let Some((index, field_ty)) = self.union_field(ty) {
                    push(vec![PathElem::Field(index)], field_ty);
                }
            }
            rustc_middle::ty::TyKind::Adt(def, args) => {
                for (variant_index, variant) in def.variants().iter_enumerated() {
                    for (field_index, field) in variant.fields.iter_enumerated() {
                        let mut elems = vec![];
                        if def.is_enum() {
                            elems.push(PathElem::Downcast(variant_index.as_usize()));
                        }
                        elems.push(PathElem::Field(field_index.as_usize()));
                        push(elems, normalize(field.ty(self.tcx, args)));
                    }
                }
            }
            rustc_middle::ty::TyKind::Closure(_, args) => {
                for (index, field_ty) in args.as_closure().upvar_tys().iter().enumerate() {
                    push(vec![PathElem::Field(index)], normalize(Unnormalized::new(field_ty)));
                }
            }
            // A pattern type such as `NonNull`'s `*const T is !null`: its field 0 is the value.
            rustc_middle::ty::TyKind::Pat(inner, _) => {
                push(vec![PathElem::Field(0)], normalize(Unnormalized::new(inner)));
            }
            rustc_middle::ty::TyKind::Array(elem, len) => {
                let elem = normalize(Unnormalized::new(elem));
                let known_len = len.try_to_target_usize(self.tcx);
                let len = known_len.unwrap_or(0);
                for index in 0..len.min(max_paths as u64) {
                    push(vec![PathElem::Index(index as usize)], elem);
                }
                // The elements past the bound, or all of them if the length is unknown.
                if (known_len.is_none() || len > max_paths as u64)
                    && self.may_hold_retag(elem, MAX_RETAG_SEARCH_DEPTH)
                {
                    cut.push(prefix);
                }
            }
            // An unsized argument passed by value (`unsized_fn_params`): a slice, whose length
            // the paths cannot enumerate, or a trait object, whose type is only known at run
            // time. Miri retags the pointers in either.
            rustc_middle::ty::TyKind::Slice(_) | rustc_middle::ty::TyKind::Dynamic(..)
                if self.may_hold_retag(ty, MAX_RETAG_SEARCH_DEPTH) =>
            {
                cut.push(prefix);
            }
            _ => {}
        }
    }

    /// Whether a value of type `ty` may hold a pointer that Miri retags when it is a function
    /// argument: a reference (a mutable one only to an `Unpin` type), or a `Box` with the global
    /// allocator, outside unions, `MaybeDangling`, `ManuallyDrop` and coroutines (see
    /// `retag_kind`). `true` for a type nested more than `depth` levels deep, which this does not
    /// inspect, and for a trait object, whose value may have any type.
    fn may_hold_retag(&self, ty: Ty, depth: usize) -> bool {
        if let Some(pointee) = ty.kind().is_ref().then(|| ty.kind().builtin_deref(true)).flatten() {
            return pointee.mutability == Mutability::Not || self.is_unpin(pointee.ty);
        }
        // A `Box` with another allocator holds a raw pointer, which Miri does not retag, and its
        // allocator, whose fields Miri visits like those of a struct: the fields are inspected
        // below.
        if self.is_box_global(ty) {
            return true;
        }
        let internal = rustc_internal::internal(self.tcx, ty);
        if internal.is_like_maybe_dangling() {
            return false;
        }
        if matches!(internal.kind(), rustc_middle::ty::TyKind::Dynamic(..)) {
            return true;
        }
        let typing_env = TypingEnv::fully_monomorphized();
        let normalize = |field_ty: Unnormalized<'tcx, rustc_middle::ty::Ty<'tcx>>| {
            rustc_internal::stable(self.tcx.normalize_erasing_regions(typing_env, field_ty))
        };
        let fields: Vec<Ty> = match internal.kind() {
            rustc_middle::ty::TyKind::Tuple(tys) => {
                tys.iter().map(|field_ty| normalize(Unnormalized::new(field_ty))).collect()
            }
            rustc_middle::ty::TyKind::Adt(def, args) if !def.is_union() => {
                def.all_fields().map(|field| normalize(field.ty(self.tcx, args))).collect()
            }
            rustc_middle::ty::TyKind::Closure(_, args) => args
                .as_closure()
                .upvar_tys()
                .iter()
                .map(|field_ty| normalize(Unnormalized::new(field_ty)))
                .collect(),
            rustc_middle::ty::TyKind::Pat(inner, _)
            | rustc_middle::ty::TyKind::Array(inner, _)
            | rustc_middle::ty::TyKind::Slice(inner) => vec![normalize(Unnormalized::new(inner))],
            _ => vec![],
        };
        if fields.is_empty() {
            return false;
        }
        depth == 0 || fields.into_iter().any(|field_ty| self.may_hold_retag(field_ty, depth - 1))
    }

    /// Whether a value of type `ty` may hold a pointer of any kind (a reference or a raw pointer,
    /// a `Box`'s included), unions and closures included: `true` past `depth` levels, and for
    /// types whose content is not known here (trait objects, coroutines, foreign types).
    /// Whether a value of `ty` may hold a union (past `depth` levels, or in a type whose fields
    /// it cannot list, it may): its typed copies keep the bytes of the union, which may hold a
    /// pointer that no pointer path lists.
    fn may_hold_union(&self, ty: Ty, depth: usize) -> bool {
        use rustc_middle::ty::TyKind as K;
        let internal = rustc_internal::internal(self.tcx, ty);
        let typing_env = TypingEnv::fully_monomorphized();
        let normalize = |field_ty: Unnormalized<'tcx, rustc_middle::ty::Ty<'tcx>>| {
            rustc_internal::stable(self.tcx.normalize_erasing_regions(typing_env, field_ty))
        };
        let fields: Vec<Ty> = match internal.kind() {
            K::Adt(def, _) if def.is_union() => return true,
            K::Bool
            | K::Char
            | K::Int(_)
            | K::Uint(_)
            | K::Float(_)
            | K::Str
            | K::Never
            | K::FnDef(..)
            | K::FnPtr(..)
            | K::RawPtr(..)
            | K::Ref(..) => return false,
            K::Tuple(tys) => {
                tys.iter().map(|field_ty| normalize(Unnormalized::new(field_ty))).collect()
            }
            K::Adt(def, args) => {
                def.all_fields().map(|field| normalize(field.ty(self.tcx, args))).collect()
            }
            K::Closure(_, args) => args
                .as_closure()
                .upvar_tys()
                .iter()
                .map(|field_ty| normalize(Unnormalized::new(field_ty)))
                .collect(),
            K::Pat(inner, _) | K::Array(inner, _) | K::Slice(inner) => {
                vec![normalize(Unnormalized::new(inner))]
            }
            _ => return true,
        };
        if fields.is_empty() {
            return false;
        }
        depth == 0 || fields.into_iter().any(|field_ty| self.may_hold_union(field_ty, depth - 1))
    }

    fn may_hold_pointer(&self, ty: Ty, depth: usize) -> bool {
        if is_pointer(ty) {
            return true;
        }
        use rustc_middle::ty::TyKind as K;
        let internal = rustc_internal::internal(self.tcx, ty);
        let typing_env = TypingEnv::fully_monomorphized();
        let normalize = |field_ty: Unnormalized<'tcx, rustc_middle::ty::Ty<'tcx>>| {
            rustc_internal::stable(self.tcx.normalize_erasing_regions(typing_env, field_ty))
        };
        let fields: Vec<Ty> = match internal.kind() {
            K::Bool
            | K::Char
            | K::Int(_)
            | K::Uint(_)
            | K::Float(_)
            | K::Str
            | K::Never
            | K::FnDef(..)
            | K::FnPtr(..) => return false,
            K::Tuple(tys) => {
                tys.iter().map(|field_ty| normalize(Unnormalized::new(field_ty))).collect()
            }
            K::Adt(def, args) => {
                def.all_fields().map(|field| normalize(field.ty(self.tcx, args))).collect()
            }
            K::Closure(_, args) => args
                .as_closure()
                .upvar_tys()
                .iter()
                .map(|field_ty| normalize(Unnormalized::new(field_ty)))
                .collect(),
            K::Pat(inner, _) | K::Array(inner, _) | K::Slice(inner) => {
                vec![normalize(Unnormalized::new(inner))]
            }
            _ => return true,
        };
        if fields.is_empty() {
            return false;
        }
        depth == 0 || fields.into_iter().any(|field_ty| self.may_hold_pointer(field_ty, depth - 1))
    }

    /// The ungated mode's paths to the values inside a value of type `ty` that may carry a
    /// pointer's provenance and that the checks read as one pointer word (`is_prov_leaf`): the
    /// pointers of `flat_paths`, in its order and within its bounds, and the function pointers,
    /// which a `transmute` lets hold any pointer. `prov_complete` says whether they are all of
    /// them. Each case of the type's kind is listed, so that a new kind fails to compile.
    fn prov_paths(&self, ty: Ty) -> Vec<Vec<PathElem>> {
        let mut out = vec![];
        self.prov_walk(ty, vec![], MAX_PATH_DEPTH, MAX_PATHS_PER_LOCAL, &mut out);
        out
    }

    fn prov_walk(
        &self,
        ty: Ty,
        prefix: Vec<PathElem>,
        depth: usize,
        max_paths: usize,
        out: &mut Vec<Vec<PathElem>>,
    ) {
        if out.len() >= max_paths || (depth == 0 && !is_prov_leaf(ty)) {
            return;
        }
        if is_prov_leaf(ty) {
            out.push(prefix);
            return;
        }
        use rustc_middle::ty::TyKind as K;
        let internal = rustc_internal::internal(self.tcx, ty);
        let typing_env = TypingEnv::fully_monomorphized();
        let normalize = |field_ty: Unnormalized<'tcx, rustc_middle::ty::Ty<'tcx>>| {
            rustc_internal::stable(self.tcx.normalize_erasing_regions(typing_env, field_ty))
        };
        let mut push = |elems: Vec<PathElem>, field_ty: Ty| {
            let mut path = prefix.clone();
            path.extend(elems);
            self.prov_walk(field_ty, path, depth - 1, max_paths, out);
        };
        match internal.kind() {
            K::Tuple(tys) => {
                for (index, field_ty) in tys.iter().enumerate() {
                    push(vec![PathElem::Field(index)], normalize(Unnormalized::new(field_ty)));
                }
            }
            K::Adt(def, args) if !def.is_union() => {
                for (variant_index, variant) in def.variants().iter_enumerated() {
                    for (field_index, field) in variant.fields.iter_enumerated() {
                        let mut elems = vec![];
                        if def.is_enum() {
                            elems.push(PathElem::Downcast(variant_index.as_usize()));
                        }
                        elems.push(PathElem::Field(field_index.as_usize()));
                        push(elems, normalize(field.ty(self.tcx, args)));
                    }
                }
            }
            K::Closure(_, args) => {
                for (index, field_ty) in args.as_closure().upvar_tys().iter().enumerate() {
                    push(vec![PathElem::Field(index)], normalize(Unnormalized::new(field_ty)));
                }
            }
            K::Pat(inner, _) => push(vec![PathElem::Field(0)], normalize(Unnormalized::new(inner))),
            K::Array(elem, len) => {
                let elem = normalize(Unnormalized::new(elem));
                let len = len.try_to_target_usize(self.tcx).unwrap_or(0);
                for index in 0..len.min(max_paths as u64) {
                    push(vec![PathElem::Index(index as usize)], elem);
                }
            }
            // Leaves (`is_prov_leaf` took them), values without provenance, and values the paths
            // do not enter: unions, unsized values, coroutines, and the kinds a monomorphic body
            // does not have (`prov_complete` counts them as holding a pointer).
            K::RawPtr(..)
            | K::Ref(..)
            | K::FnPtr(..)
            | K::Bool
            | K::Char
            | K::Int(_)
            | K::Uint(_)
            | K::Float(_)
            | K::Str
            | K::Never
            | K::FnDef(..)
            | K::Adt(..)
            | K::Foreign(_)
            | K::Slice(_)
            | K::Dynamic(..)
            | K::UnsafeBinder(_)
            | K::CoroutineClosure(..)
            | K::Coroutine(..)
            | K::CoroutineWitness(..)
            | K::View(..)
            | K::Alias(..)
            | K::Param(_)
            | K::Bound(..)
            | K::Placeholder(_)
            | K::Infer(_)
            | K::Error(_) => {}
        }
    }

    /// Whether `prov_paths(ty)` lists every value inside a value of type `ty` that may carry a
    /// pointer's provenance: nothing that may (`may_carry_provenance`) is past the bounds, in an
    /// array past them, unsized, a coroutine, or of a kind the walk does not enter. With
    /// `unions`, a union counts as listed (the escape bit sees the pointers converted into it);
    /// without, a union with bytes may hold any pointer. Each case of the type's kind is listed.
    fn prov_complete(&self, ty: Ty, unions: bool) -> bool {
        let mut count = 0;
        self.prov_complete_at(ty, MAX_PATH_DEPTH, MAX_PATHS_PER_LOCAL, unions, &mut count)
    }

    fn prov_complete_at(
        &self,
        ty: Ty,
        depth: usize,
        max_paths: usize,
        unions: bool,
        count: &mut usize,
    ) -> bool {
        if *count >= max_paths || (depth == 0 && !is_prov_leaf(ty)) {
            return !self.may_carry_provenance(ty, MAX_RETAG_SEARCH_DEPTH);
        }
        if is_prov_leaf(ty) {
            *count += 1;
            return true;
        }
        use rustc_middle::ty::TyKind as K;
        let internal = rustc_internal::internal(self.tcx, ty);
        let typing_env = TypingEnv::fully_monomorphized();
        let normalize = |field_ty: Unnormalized<'tcx, rustc_middle::ty::Ty<'tcx>>| {
            rustc_internal::stable(self.tcx.normalize_erasing_regions(typing_env, field_ty))
        };
        let all = |tys: Vec<Ty>, count: &mut usize| {
            tys.into_iter().all(|field_ty| {
                self.prov_complete_at(field_ty, depth - 1, max_paths, unions, count)
            })
        };
        match internal.kind() {
            K::Adt(def, _) if def.is_union() => unions || !self.may_carry_provenance(ty, 1),
            K::Tuple(tys) => all(
                tys.iter().map(|field_ty| normalize(Unnormalized::new(field_ty))).collect(),
                count,
            ),
            K::Adt(def, args) => all(
                def.variants()
                    .iter()
                    .flat_map(|variant| variant.fields.iter())
                    .map(|field| normalize(field.ty(self.tcx, args)))
                    .collect(),
                count,
            ),
            K::Closure(_, args) => all(
                args.as_closure()
                    .upvar_tys()
                    .iter()
                    .map(|field_ty| normalize(Unnormalized::new(field_ty)))
                    .collect(),
                count,
            ),
            K::Pat(inner, _) => all(vec![normalize(Unnormalized::new(inner))], count),
            K::Array(elem, len) => {
                let elem = normalize(Unnormalized::new(elem));
                let known_len = len.try_to_target_usize(self.tcx);
                let len = known_len.unwrap_or(0);
                let listed = all(vec![elem; len.min(max_paths as u64) as usize], count);
                listed
                    && !((known_len.is_none() || len > max_paths as u64)
                        && self.may_carry_provenance(elem, MAX_RETAG_SEARCH_DEPTH))
            }
            K::Bool | K::Char | K::Int(_) | K::Uint(_) | K::Float(_) | K::Str | K::Never => true,
            K::FnDef(..) => true,
            // `is_prov_leaf` took them.
            K::RawPtr(..) | K::Ref(..) | K::FnPtr(..) => true,
            K::Foreign(_)
            | K::Slice(_)
            | K::Dynamic(..)
            | K::UnsafeBinder(_)
            | K::CoroutineClosure(..)
            | K::Coroutine(..)
            | K::CoroutineWitness(..)
            | K::View(..)
            | K::Alias(..)
            | K::Param(_)
            | K::Bound(..)
            | K::Placeholder(_)
            | K::Infer(_)
            | K::Error(_) => !self.may_carry_provenance(ty, MAX_RETAG_SEARCH_DEPTH),
        }
    }

    /// Whether a value of type `ty` may carry a pointer's provenance (past `depth` levels it
    /// may): a pointer, a function pointer, a union with bytes (a union keeps the bytes it is
    /// given, provenance included), what holds one, and every kind whose values the checks cannot
    /// list. Integers, floats, `bool`, `char` and `str` carry none: a typed copy at such a type
    /// drops the provenance. Each case of the type's kind is listed.
    fn may_carry_provenance(&self, ty: Ty, depth: usize) -> bool {
        use rustc_middle::ty::TyKind as K;
        let internal = rustc_internal::internal(self.tcx, ty);
        let typing_env = TypingEnv::fully_monomorphized();
        let normalize = |field_ty: Unnormalized<'tcx, rustc_middle::ty::Ty<'tcx>>| {
            rustc_internal::stable(self.tcx.normalize_erasing_regions(typing_env, field_ty))
        };
        let fields: Vec<Ty> = match internal.kind() {
            K::Bool | K::Char | K::Int(_) | K::Uint(_) | K::Float(_) | K::Str | K::Never => {
                return false;
            }
            K::FnDef(..) => return false,
            K::RawPtr(..) | K::Ref(..) | K::FnPtr(..) => return true,
            K::Adt(def, _) if def.is_union() => {
                return ty.layout().map_or(true, |layout| layout.shape().size.bytes() != 0);
            }
            K::Tuple(tys) => {
                tys.iter().map(|field_ty| normalize(Unnormalized::new(field_ty))).collect()
            }
            K::Adt(def, args) => {
                def.all_fields().map(|field| normalize(field.ty(self.tcx, args))).collect()
            }
            K::Closure(_, args) => args
                .as_closure()
                .upvar_tys()
                .iter()
                .map(|field_ty| normalize(Unnormalized::new(field_ty)))
                .collect(),
            K::Pat(inner, _) | K::Array(inner, _) | K::Slice(inner) => {
                vec![normalize(Unnormalized::new(inner))]
            }
            K::Foreign(_)
            | K::Dynamic(..)
            | K::UnsafeBinder(_)
            | K::CoroutineClosure(..)
            | K::Coroutine(..)
            | K::CoroutineWitness(..)
            | K::View(..)
            | K::Alias(..)
            | K::Param(_)
            | K::Bound(..)
            | K::Placeholder(_)
            | K::Infer(_)
            | K::Error(_) => return true,
        };
        if fields.is_empty() {
            return false;
        }
        depth == 0
            || fields.into_iter().any(|field_ty| self.may_carry_provenance(field_ty, depth - 1))
    }

    /// Whether `flat_paths(ty)` lists every pointer a value of type `ty` may hold, raw pointers
    /// included: nothing that may hold one is past its depth or path bounds, in a union, an
    /// array past the bound, an unsized value, a coroutine or a type it does not walk. The walk
    /// is `pointer_paths`'s, in its order.
    fn flat_paths_complete(&self, ty: Ty) -> bool {
        let mut count = 0;
        self.paths_complete(ty, MAX_PATH_DEPTH, MAX_PATHS_PER_LOCAL, false, &mut count)
    }

    /// Whether the paths of `ty` within `depth` levels and `max_paths` paths list every pointer
    /// it may hold; with `unions`, the pointers inside a union count as listed.
    fn paths_complete(
        &self,
        ty: Ty,
        depth: usize,
        max_paths: usize,
        unions: bool,
        count: &mut usize,
    ) -> bool {
        if unions
            && let rustc_middle::ty::TyKind::Adt(def, _) =
                rustc_internal::internal(self.tcx, ty).kind()
            && def.is_union()
        {
            return true;
        }
        if *count >= max_paths || (depth == 0 && !is_pointer(ty)) {
            return !self.may_hold_pointer(ty, MAX_RETAG_SEARCH_DEPTH);
        }
        if is_pointer(ty) {
            *count += 1;
            return true;
        }
        use rustc_middle::ty::TyKind as K;
        let internal = rustc_internal::internal(self.tcx, ty);
        let typing_env = TypingEnv::fully_monomorphized();
        let normalize = |field_ty: Unnormalized<'tcx, rustc_middle::ty::Ty<'tcx>>| {
            rustc_internal::stable(self.tcx.normalize_erasing_regions(typing_env, field_ty))
        };
        let all = |tys: Vec<Ty>, count: &mut usize| {
            tys.into_iter()
                .all(|field_ty| self.paths_complete(field_ty, depth - 1, max_paths, unions, count))
        };
        match internal.kind() {
            K::Tuple(tys) => all(
                tys.iter().map(|field_ty| normalize(Unnormalized::new(field_ty))).collect(),
                count,
            ),
            K::Adt(def, args) if !def.is_union() => all(
                def.variants()
                    .iter()
                    .flat_map(|variant| variant.fields.iter())
                    .map(|field| normalize(field.ty(self.tcx, args)))
                    .collect(),
                count,
            ),
            K::Closure(_, args) => all(
                args.as_closure()
                    .upvar_tys()
                    .iter()
                    .map(|field_ty| normalize(Unnormalized::new(field_ty)))
                    .collect(),
                count,
            ),
            K::Pat(inner, _) => all(vec![normalize(Unnormalized::new(inner))], count),
            K::Array(elem, len) => {
                let elem = normalize(Unnormalized::new(elem));
                let known_len = len.try_to_target_usize(self.tcx);
                let len = known_len.unwrap_or(0);
                let listed = all(vec![elem; len.min(max_paths as u64) as usize], count);
                listed
                    && !((known_len.is_none() || len > max_paths as u64)
                        && self.may_hold_pointer(elem, MAX_RETAG_SEARCH_DEPTH))
            }
            K::Bool
            | K::Char
            | K::Int(_)
            | K::Uint(_)
            | K::Float(_)
            | K::Str
            | K::Never
            | K::FnDef(..)
            | K::FnPtr(..) => true,
            // Unions, unsized values, trait objects, coroutines, the pointers that `is_pointer`
            // took, and the kinds a monomorphic body does not have: `pointer_paths` lists none
            // of their pointers but a union's with one field of bytes (`union_field`), which the
            // checks that need every pointer of a value (the footprint stubs' placement and
            // separation, retags at the caller's type) still count as unknown. Each kind is
            // listed, so that a new one fails to compile.
            K::Adt(..)
            | K::Foreign(_)
            | K::Slice(_)
            | K::RawPtr(..)
            | K::Ref(..)
            | K::UnsafeBinder(_)
            | K::Dynamic(..)
            | K::CoroutineClosure(..)
            | K::Coroutine(..)
            | K::CoroutineWitness(..)
            | K::View(..)
            | K::Alias(..)
            | K::Param(_)
            | K::Bound(..)
            | K::Placeholder(_)
            | K::Infer(_)
            | K::Error(_) => !self.may_hold_pointer(ty, MAX_RETAG_SEARCH_DEPTH),
        }
    }

    /// The check that the pointee of `ptr`, a pointer of a stubbed call, holds a value of its type
    /// (`Action::FpArgValid`), where the footprint's proof covered it with values of its type
    /// only: a caller may leave any bytes in memory, which the body can read through a cast pointer
    /// and branch on, and the proof's harness writes `kani::any()` values there. The generated
    /// pointer harness covers a raw pointer's pointee byte by byte where it fits in its `window`
    /// (its buffer holds any bytes); a reference's, a `Box`'s, a raw pointer's past the window and
    /// a pointer's stored in an argument's pointee (`window` 0) are the harness's own. A pointee
    /// whose every byte pattern is a value needs no check (`havoc_complete` with `any_bytes`, or
    /// `str`, whose bytes have no validity requirement); an unsized one that does counts as an
    /// unknown pointer.
    fn fp_input_valid(&self, body: &MutableBody, ptr: &Place, window: u64) -> Option<Action> {
        let ptr_ty = ptr.ty(body.locals()).ok()?;
        let pointee = ptr_ty.kind().builtin_deref(true)?.ty;
        let unknown = Action::FpArg {
            tag: TagValue::Const(UNKNOWN_TAG),
            ptr: None,
            generated: false,
            align: 1,
        };
        let size = pointee
            .layout()
            .ok()
            .filter(|layout| layout.shape().is_sized())
            .map(|layout| layout.shape().size.bytes() as u64);
        let Some(size) = size else {
            let free = havoc_complete(self.tcx, pointee, true, 0)
                || matches!(pointee.kind().rigid(), Some(RigidTy::Str));
            return if free { None } else { Some(unknown) };
        };
        match value_check(self.tcx, pointee, false) {
            ValueCheck::None => None,
            _ if ptr_ty.kind().is_raw_ptr() && size <= window => None,
            ValueCheck::Exact => Some(Action::FpArgValid { ptr: ptr.clone() }),
            ValueCheck::Unknown => Some(unknown),
        }
    }

    /// The check of the value of the argument `local`, of type `ty`, of a stubbed call (ungated
    /// mode, `Action::FpArgValueValid`), unless it is a pointer or a `Box`, whose value is the
    /// placement's: none where every byte pattern is a value, an unknown placement where the
    /// checks cannot tell its values (its slice references count, as their lengths are checked at
    /// their own paths, `fp_len_valid`).
    fn fp_value_valid(&self, local: Local, ty: Ty) -> Option<Action> {
        if !self.pass.footprints_ungated
            || is_pointer(ty)
            || matches!(ty.kind().rigid(), Some(RigidTy::Adt(def, _)) if def.is_box())
        {
            return None;
        }
        match value_check(self.tcx, ty, true) {
            ValueCheck::None => None,
            ValueCheck::Exact => Some(Action::FpArgValueValid { local }),
            ValueCheck::Unknown => Some(Action::FpArg {
                tag: TagValue::Const(UNKNOWN_TAG),
                ptr: None,
                generated: false,
                align: 1,
            }),
        }
    }

    /// The check of the length of the pointer `ptr`, at `path` in an argument of type `ty`, of a
    /// stubbed call (ungated mode, `Action::FpArgLenValid`), where it is a slice reference or a
    /// `Box`'s slice pointer: a reference's pointee fits in `isize::MAX` bytes, which the proof's
    /// harness never exceeds and the valid-value predicate does not check.
    fn fp_len_valid(
        &self,
        body: &MutableBody,
        ty: Ty,
        path: &[PathElem],
        ptr: &Place,
    ) -> Option<Action> {
        if !self.pass.footprints_ungated {
            return None;
        }
        let ptr_ty = ptr.ty(body.locals()).ok()?;
        if !ptr_ty.kind().is_ref() && !self.is_box_pointer(ty, path) {
            return None;
        }
        let elem = match ptr_ty.kind().builtin_deref(true)?.ty.kind().rigid() {
            Some(RigidTy::Slice(elem)) => elem.layout().ok()?.shape().size.bytes() as u64,
            Some(RigidTy::Str) => 1,
            _ => return None,
        };
        Some(Action::FpArgLenValid { ptr: ptr.clone(), elem })
    }

    /// The pointers stored by value in the pointee of the pointer at `path` inside the argument
    /// `base`, of type `ty`, for the placement check of the ungated mode (`Action::FpArg`) and the
    /// proof's separate cover (`Action::FpSep`). The body can read them through the argument's
    /// own pointer without failing its proof, and compare them with its other pointers, so they
    /// count as the arguments' own do: a proof whose harness stored a pointer to a separate
    /// object there never runs a placement where the stored pointer meets another pointer of the
    /// call. One level is enough: a pointer stored behind one of these is read through a
    /// pointer whose tag the proof forgot (`aliasing_forget_all`), which fails as undecided
    /// where its bytes are tracked.
    ///
    /// Each is the place of the stored pointer, behind the argument's pointer, with its tag (in
    /// shadow memory) and its pointee's alignment, where the argument's pointee is
    /// dereferenceable at the call, a reference's or a `Box`'s, and its pointers are all listed.
    /// `None` stands for pointers that the check cannot find, where the pointee may hold one:
    /// behind a raw pointer, which may dangle, in an unsized pointee, past the bounds of the
    /// paths, or in an enum's variant. The pointer at `path` itself is the caller's to count;
    /// where it has no place (in an enum's variant), it is unknown already, and this adds nothing.
    fn stored_pointers(
        &self,
        body: &MutableBody,
        base: &Place,
        ty: Ty,
        path: &[PathElem],
    ) -> Vec<Option<(TagValue, Place, u64)>> {
        let Some((place, guard)) = self.path_place_from(base, ty, path) else { return vec![] };
        if !guard.is_empty() {
            return vec![];
        }
        let Ok(ptr_ty) = place.ty(body.locals()) else { return vec![None] };
        let Some(pointee) = ptr_ty.kind().builtin_deref(true).map(|deref| deref.ty) else {
            return vec![];
        };
        if !self.may_hold_pointer(pointee, MAX_RETAG_SEARCH_DEPTH) {
            return vec![];
        }
        let dereferenceable = ptr_ty.kind().is_ref() || self.is_box_pointer(ty, path);
        let sized = pointee.layout().is_ok_and(|layout| layout.shape().is_sized());
        if !dereferenceable || !sized || !self.flat_paths_complete(pointee) {
            return vec![None];
        }
        let mut behind = place;
        behind.projection.push(ProjectionElem::Deref);
        self.flat_paths(pointee)
            .into_iter()
            .map(|inner| {
                let (stored, guard) = self.path_place_from(&behind, pointee, &inner)?;
                if !guard.is_empty() {
                    return None;
                }
                let stored_pointee = stored.ty(body.locals()).ok()?.kind().builtin_deref(true)?.ty;
                let align = stored_pointee
                    .layout()
                    .ok()
                    .map(|layout| layout.shape().abi_align)
                    .unwrap_or(1);
                Some((self.place_ptr_tag(&behind, &inner), stored, align))
            })
            .collect()
    }

    /// Whether the pointer at `path` inside a value of type `ty` is the pointer of a `Box` there,
    /// with any allocator: `Box.0: BoxRaw`, `BoxRaw.0: NonNull`, `NonNull.0: pattern type`,
    /// field 0 of which is the pointer (as in `retag_kind`).
    fn is_box_pointer(&self, ty: Ty, path: &[PathElem]) -> bool {
        let Some(tys) = self.path_tys(ty, path) else { return false };
        let n = tys.len();
        n >= 5
            && n == path.len() + 1
            && matches!(tys[n - 5].kind().rigid(), Some(RigidTy::Adt(def, _)) if def.is_box())
            && tys[n - 1].kind().is_raw_ptr()
            && path[path.len() - 4..].iter().all(|elem| matches!(elem, PathElem::Field(0)))
    }

    /// The guards of the retags Miri performs on the pointers inside the part at `root` of the
    /// value at `base` (of type `ty`) that the tracked paths leave out, when a function starts
    /// (`base` is an argument) or when the value is copied with a retag: each such pointer's own
    /// guard, enumerated within bounds of their own (`MAX_CUT_PATHS`), and for a part these
    /// bounds cut again, the guard down to that part. `seen` holds the paths already reported,
    /// and `tracked` the tracked ones.
    fn untracked_retags(
        &self,
        base: &Place,
        ty: Ty,
        root: &[PathElem],
        tracked: &HashSet<Vec<PathElem>>,
        seen: &mut HashSet<Vec<PathElem>>,
        out: &mut Vec<Guard>,
    ) {
        // Miri retags nothing inside `MaybeDangling` or `ManuallyDrop`.
        let dangling = |path: &[PathElem]| {
            self.path_tys(ty, path).is_some_and(|tys| {
                tys.iter()
                    .any(|ty| rustc_internal::internal(self.tcx, *ty).is_like_maybe_dangling())
            })
        };
        let guard =
            |path: &[PathElem]| self.path_place_from(base, ty, path).map_or(vec![], |(_, g)| g);
        if dangling(root) {
            return;
        }
        let Some(root_ty) = self.path_tys(ty, root).and_then(|tys| tys.last().copied()) else {
            out.push(vec![]);
            return;
        };
        let mut inner = vec![];
        let mut cut = vec![];
        self.pointer_paths(
            root_ty,
            root.to_vec(),
            MAX_PATH_DEPTH,
            MAX_CUT_PATHS,
            &mut inner,
            &mut cut,
        );
        for path in inner {
            if !tracked.contains(&path)
                && self.retag_kind(ty, &path).is_some()
                && seen.insert(path.clone())
            {
                out.push(guard(&path));
            }
        }
        for path in cut {
            if !dangling(&path) && seen.insert(path.clone()) {
                out.push(guard(&path));
            }
        }
    }

    /// The pointers of a value of type `ty` copied with a retag to `place`: the paths that the
    /// copy retags (those of `flat_paths`), and the guards of the retags Miri performs on the
    /// pointers these paths leave out (past `MAX_PATH_DEPTH` or `MAX_PATHS_PER_LOCAL`), which the
    /// checks cannot perform. Each retag reads through the pointer's tag, which can disable or
    /// freeze other tags: skipping it would miss the violations that read causes.
    fn copy_retag_paths(&self, place: &Place, ty: Ty) -> (Vec<Vec<PathElem>>, Vec<Guard>) {
        let mut paths = vec![];
        let mut cut = vec![];
        self.pointer_paths(ty, vec![], MAX_PATH_DEPTH, MAX_PATHS_PER_LOCAL, &mut paths, &mut cut);
        let tracked: HashSet<Vec<PathElem>> = paths.iter().cloned().collect();
        let mut seen = HashSet::new();
        let mut untracked = vec![];
        for root in cut {
            self.untracked_retags(place, ty, &root, &tracked, &mut seen, &mut untracked);
        }
        (paths, untracked)
    }

    /// The retags of the validation at the source type that Miri performs for `rvalue`, written to
    /// a place of type `lhs_ty`, before those at the destination type: a transmute, and a shared
    /// reborrow rvalue into another type (both `copy_op_allow_transmute`). `None` if there are
    /// none: the types are equal, or the source holds no reference or `Box` Miri retags.
    fn source_view_retag(
        &self,
        body: &MutableBody,
        rvalue: &Rvalue,
        lhs_ty: Ty,
    ) -> Option<SourceView> {
        let src_ty = match rvalue {
            Rvalue::Cast(CastKind::Transmute, operand, _) => operand.ty(body.locals()).ok()?,
            Rvalue::Reborrow(_, Mutability::Not, place) => place.ty(body.locals()).ok()?,
            _ => return None,
        };
        if src_ty == lhs_ty || !self.may_hold_retag(src_ty, MAX_RETAG_SEARCH_DEPTH) {
            return None;
        }
        let mut src_paths = vec![];
        let mut cut = vec![];
        self.pointer_paths(
            src_ty,
            vec![],
            MAX_PATH_DEPTH,
            MAX_PATHS_PER_LOCAL,
            &mut src_paths,
            &mut cut,
        );
        let mut dst_paths = vec![];
        let mut dst_cut = vec![];
        self.pointer_paths(
            lhs_ty,
            vec![],
            MAX_PATH_DEPTH,
            MAX_PATHS_PER_LOCAL,
            &mut dst_paths,
            &mut dst_cut,
        );
        // No pointer in the destination: nothing to match, the retags only read.
        if dst_paths.is_empty() && dst_cut.is_empty() && cut.is_empty() {
            let paths = src_paths
                .iter()
                .filter_map(|path| self.retag_kind(src_ty, path).map(|kind| (path.clone(), kind)))
                .collect();
            return Some(SourceView::ReadSource { paths });
        }
        // One pointer on each side: the checks give the destination's pointer the tag of the
        // source's (`rvalue_subtag`), so they take them to be the same bytes, and the retag at the
        // source type is a retag of the destination's pointer with the source's kind, over the
        // source's pointee type (`RetagSite::pointee`). That needs a pointer to it at the same
        // address: one to a sized type, or to a slice or `str` (a slice keeps its length in the
        // pointer). A trait object's vtable cannot stand for another's.
        if let ([src], [dst]) = (src_paths.as_slice(), dst_paths.as_slice())
            && cut.is_empty()
        {
            let kind = self.retag_kind(src_ty, src)?;
            if let (Some(src_pointee), Some(dst_pointee)) =
                (self.path_pointee(src_ty, src), self.path_pointee(lhs_ty, dst))
            {
                let slice =
                    |ty: Ty| matches!(ty.kind(), TyKind::RigidTy(RigidTy::Slice(_) | RigidTy::Str));
                if src_pointee == dst_pointee {
                    return Some(SourceView::Retag { path: dst.clone(), kind, pointee: None });
                }
                if self.is_sized(src_pointee) || (slice(src_pointee) && slice(dst_pointee)) {
                    return Some(SourceView::Retag {
                        path: dst.clone(),
                        kind,
                        pointee: Some(src_pointee),
                    });
                }
            }
        }
        Some(SourceView::Unmodeled)
    }

    /// The reads of Miri's retags at the source type of a transmute into a type that holds no
    /// pointer (`SourceView::ReadSource`): a read through each of the source operand's references
    /// and `Box`es, with its tag, as the retag's read, which creates no tag here because the
    /// destination keeps none. The operand must be a place whose pointers have tag locals; for
    /// any other one (a constant, a place in memory, a pointer past the bounds), the transmute
    /// fails as unsupported.
    fn source_reads(
        &self,
        body: &MutableBody,
        rvalue: &Rvalue,
        paths: &[(Vec<PathElem>, RetagKind)],
    ) -> Vec<Action> {
        let unmodeled = || vec![Action::Unsupported { msg: MSG_UNMODELED_TRANSMUTE.to_string() }];
        let Rvalue::Cast(CastKind::Transmute, Operand::Copy(src) | Operand::Move(src), _) = rvalue
        else {
            return unmodeled();
        };
        let Ok(src_ty) = src.ty(body.locals()) else { return unmodeled() };
        let Some((local, prefix)) = path_key(src).filter(|_| !self.is_memory(src)) else {
            return unmodeled();
        };
        let mut actions = vec![];
        for (path, kind) in paths {
            let mut full = prefix.clone();
            full.extend_from_slice(path);
            let (Some(tag_local), Some((ptr, guard))) =
                (self.tags.get(&(local, full)).copied(), self.path_place_from(src, src_ty, path))
            else {
                return unmodeled();
            };
            actions.extend(self.retag_read(body, &ptr, *kind, TagValue::Local(tag_local), guard));
        }
        actions
    }

    /// The pointee type of the pointer at `path` of a value of type `ty`.
    fn path_pointee(&self, ty: Ty, path: &[PathElem]) -> Option<Ty> {
        self.path_tys(ty, path)
            .and_then(|tys| tys.last().copied())
            .and_then(|leaf| leaf.kind().builtin_deref(true))
            .map(|pointee| pointee.ty)
    }

    /// For an unsizing cast of a value holding one pointer, to a place of type `lhs_ty`: the path
    /// of the destination's pointer and the source's pointee type, if it is sized. Miri retags the
    /// result with the size and `UnsafeCell`s of its dynamic type, which is that type.
    fn unsize_source(
        &self,
        body: &MutableBody,
        rvalue: &Rvalue,
        lhs_ty: Ty,
    ) -> Option<(Vec<PathElem>, Ty)> {
        let Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::Unsize), operand, _) = rvalue
        else {
            return None;
        };
        let src_ty = operand.ty(body.locals()).ok()?;
        let (src_paths, dst_paths) = (self.flat_paths(src_ty), self.flat_paths(lhs_ty));
        let ([src], [dst]) = (src_paths.as_slice(), dst_paths.as_slice()) else { return None };
        let pointee = self.path_pointee(src_ty, src)?;
        (self.is_sized(pointee) && Some(pointee) != self.path_pointee(lhs_ty, dst))
            .then(|| (dst.clone(), pointee))
    }

    /// The retags Miri performs, in order, on the pointer at `path` of a value of type `ty` written
    /// under the default retag mode: the one at the source type of a transmute (`source_view`),
    /// then the one at the destination type, over the source's pointee for an unsizing cast
    /// (`unsize`).
    fn default_retag_sites(
        &self,
        ty: Ty,
        path: &[PathElem],
        source_view: &Option<SourceView>,
        unsize: &Option<(Vec<PathElem>, Ty)>,
    ) -> Vec<RetagSite> {
        let mut sites = vec![];
        if let Some(SourceView::Retag { path: src_path, kind, pointee }) = source_view
            && src_path.as_slice() == path
        {
            sites.push(RetagSite { kind: *kind, pointee: *pointee });
        }
        if let Some(kind) = self.retag_kind(ty, path) {
            let pointee = unsize
                .as_ref()
                .and_then(|(dst, pointee)| (dst.as_slice() == path).then_some(*pointee));
            sites.push(RetagSite { kind, pointee });
        }
        sites
    }

    /// The pointer through which a retag at `site` of the pointer at `ptr` reaches its referent:
    /// `ptr` itself, or a new raw pointer to the site's pointee type with its address, set by an
    /// action pushed to `actions` (`Action::CastPtr`).
    fn retag_pointer(
        &self,
        body: &mut MutableBody,
        ptr: &Place,
        site: RetagSite,
        actions: &mut Vec<Action>,
    ) -> Place {
        let Some(pointee) = site.pointee else { return ptr.clone() };
        let span = body.blocks()[0].terminator.source_info.span;
        let dest = body.new_local(Ty::new_ptr(pointee, Mutability::Not), span, Mutability::Mut);
        actions.push(Action::CastPtr { dest, ptr: ptr.clone(), pointee });
        Place::from(dest)
    }

    /// The locals of the body whose tags no pointer outside them holds, for which a retag without
    /// a protector that moves them creates a tag that only repeats its parent (see
    /// `retag_parent_owned`):
    ///
    /// - compiler temporaries, neither address-taken nor in memory, assigned once (as a whole) by
    ///   a reference that creates a tag or a statement with default-mode retags (a copy with a
    ///   retag, an aggregate, a transmute, ...), each of which gives every reference and global
    ///   Box of the value a tag of its own (an aggregate's are its operands' when those are such
    ///   temporaries), and used once, by the statement that moves them;
    /// - the returned value, if every write to it is such a statement or a direct call of an
    ///   instrumented function (whose returned tags are again its own), nothing reads or borrows
    ///   it, and it is not in memory (the second result).
    fn owned_tag_locals(&self, body: &MutableBody) -> (HashSet<Local>, bool) {
        /// Mentions of each local, outside storage markers and debug information, and its
        /// non-mutating ones.
        struct Uses {
            all: Vec<usize>,
            reads: Vec<usize>,
        }
        impl MirVisitor for Uses {
            fn visit_statement(&mut self, stmt: &Statement, location: Location) {
                if !matches!(
                    stmt.kind,
                    StatementKind::StorageLive(_) | StatementKind::StorageDead(_)
                ) {
                    self.super_statement(stmt, location);
                }
            }
            fn visit_var_debug_info(&mut self, _: &rustc_public::mir::VarDebugInfo) {}
            fn visit_local(&mut self, local: &Local, ptx: PlaceContext, _: Location) {
                self.all[*local] += 1;
                if !ptx.is_mutating() {
                    self.reads[*local] += 1;
                }
            }
        }
        let n = body.locals().len();
        let mut uses = Uses { all: vec![0; n], reads: vec![0; n] };
        for block in body.blocks() {
            uses.visit_basic_block(block);
        }
        // A statement that retags the references and `Box`es it writes under the default retag
        // mode gives each a tag of its own: a child of its source's (`default_mode_retags`), or,
        // for an aggregate's operand that is such a temporary, the operand's own.
        let fresh = |rvalue: &Rvalue| match rvalue {
            Rvalue::Ref(_, kind, place) => self.ref_creates_tag(body, kind, place),
            _ => default_mode_retags(rvalue),
        };
        let mut defs = vec![0usize; n];
        let mut fresh_defs = vec![true; n];
        let mut ret_fresh_writes = true;
        let mut returns = 0;
        for block in body.blocks() {
            for stmt in &block.statements {
                match &stmt.kind {
                    StatementKind::Assign(place, rvalue) if place.local == 0 => {
                        ret_fresh_writes &= fresh(rvalue);
                    }
                    StatementKind::Assign(place, rvalue) if place.projection.is_empty() => {
                        defs[place.local] += 1;
                        fresh_defs[place.local] &= fresh(rvalue);
                    }
                    StatementKind::Assign(place, _) => defs[place.local] += 2,
                    _ => {}
                }
            }
            match &block.terminator.kind {
                TerminatorKind::Call { func, destination, .. } if destination.local == 0 => {
                    ret_fresh_writes &= direct_callee(body, func).is_some_and(|instance| {
                        is_instrumented(instance) && KaniFunction::try_from(instance).is_err()
                    });
                }
                TerminatorKind::Call { destination, .. } => defs[destination.local] += 2,
                TerminatorKind::Return => returns += 1,
                _ => {}
            }
        }
        let unshared =
            |local: Local| !self.address_taken.contains(&local) && !self.in_memory.contains(&local);
        let temps = (1..n)
            .filter(|local| defs[*local] == 1 && fresh_defs[*local] && uses.all[*local] == 2)
            .filter(|local| unshared(*local))
            .collect();
        // `Return` mentions the returned value without mutating it.
        let ret = ret_fresh_writes && uses.reads[0] == returns && unshared(0);
        (temps, ret)
    }

    /// The references of `dead_after_call` that need no tag of their own: each is created by a
    /// reborrow, with a new tag, in the block whose call then consumes it, where the callee, which
    /// the checks instrument, retags it with a protector when it starts (Miri's function-entry
    /// retag). Such a reborrow and that retag give the reference two tags, the reborrow's, held by
    /// nothing but the reference until the call consumes it, and its child, the callee's: both
    /// read the referent through their parent, and the child starts with the permission of a fresh
    /// reference of the same type, with a protector. Without the reborrow's tag, the callee's retag
    /// reads the same bytes through the reborrow's parent and gives the child to it. That allows
    /// and forbids the same accesses:
    /// - between the reborrow and the callee's retag only reads happen (the statements after the
    ///   reborrow are moves, copies and constants between locals outside memory, with no retag,
    ///   or have no effect; nothing is passed in place; the call reads its `copy` arguments and
    ///   the callee's retags only read), which leave a fresh reference's permission as it was and
    ///   are each the same read either way, so the retag's read through the reborrow's tag is the
    ///   read through its parent (it cannot fail where that one does not, the reborrow's tag being
    ///   fresh). The statements between also leave the exposed tags as they were: a read through
    ///   a pointer made from an integer passes if a tag exposed when it runs allows it, so after
    ///   an exposing cast between them (`&raw const x as usize` as another argument) the callee's
    ///   read could pass where the reborrow's fails. Any other statement ends the window;
    /// - after it, nothing accesses memory through the reborrow's tag itself, so every access is
    ///   local to both tags or foreign to both, and the reborrow's tag, which started with the
    ///   child's permission and has no protector, forbids nothing the child allows.
    ///
    /// The read the reborrow does is the retag's, which then comes right after it with only reads
    /// between: the reborrow keeps no read either.
    ///
    /// If the callee only reads (`read_only_entry`), its entry retag is only its read: neither tag
    /// is created, and the argument of `read_only_entry` covers both, fresh and never written.
    ///
    /// Only for direct calls of a function with a body that the checks instrument (not a Kani
    /// function, an intrinsic, a foreign function, a shim, a function that cannot return, or a
    /// `Formatter` helper that `RustcIntrinsicsPass` sends to a Kani model after this pass,
    /// `fmt_derive_helper_model`, so that the body the checks instrument does not run) whose
    /// argument slot for the reference is one the callee reads its tag from (`arg_slots`, below
    /// `MAX_ARG_TAGS`): its entry retag is certain. And only if the reference's type is exactly the
    /// type of the callee's parameter: the entry retag then reads the same bytes and gives the
    /// same permission as the reborrow. A call can pass another type: `FnMut::call_mut` of an `Fn`
    /// closure resolves to the closure's body, which takes `&F` where the caller passes `&mut F`,
    /// so that the entry retag reads no `UnsafeCell` byte and is Frozen where the reborrow is
    /// Reserved, and the reborrow's own checks would be lost. A call whose `move` arguments or destination
    /// are not locals outside memory may pass places in place, whose protection writes them
    /// before the callee starts (`in_place_protections`), so it is left out.
    ///
    /// Only for the watched-tag monitor, which drops no tag: the tag-table monitor drops the
    /// callee's entry tag with the reborrow's after the call (`aliasing_drop_tag` drops every tag
    /// from the given one up), so without the reborrow's tag it would keep every call's entry tag
    /// and run out of tags. And not with footprint contracts: their machinery has no entry retags
    /// (`FpContext::transparent`), and their proofs and stubs describe the retags a call makes.
    ///
    /// Returns the references, each with the place it is created through, and the locals of
    /// those places.
    fn pass_through_reborrows(
        &self,
        body: &MutableBody,
    ) -> (HashMap<Local, Place>, HashSet<Local>) {
        if !self.pass.watched || self.fp.enabled {
            return (HashMap::new(), HashSet::new());
        }
        let dropped: HashSet<Local> = body
            .blocks()
            .iter()
            .filter_map(|block| match &block.terminator.kind {
                TerminatorKind::Drop { place, .. } => Some(place.local),
                _ => None,
            })
            .collect();
        let outside_memory = |local: Local| {
            !self.address_taken.contains(&local)
                && !self.in_memory.contains(&local)
                && !dropped.contains(&local)
        };
        let plain = |place: &Place| place.projection.is_empty() && outside_memory(place.local);
        let mut pass_through = HashMap::new();
        let mut parents = HashSet::new();
        for block in body.blocks() {
            let TerminatorKind::Call { func, args, destination, .. } = &block.terminator.kind
            else {
                continue;
            };
            let Some(instance) = direct_callee(body, func) else { continue };
            if !matches!(instance.kind, InstanceKind::Item)
                || instance.is_foreign_item()
                || !instance.has_body()
                || !is_instrumented(instance)
                || is_panic_only(instance)
                || fmt_derive_helper_model(&self.tcx, instance.def.def_id()).is_some()
                || !plain(destination)
                || args.iter().any(|arg| matches!(arg, Operand::Move(place) if !plain(place)))
            {
                continue;
            }
            let layout = arg_layout(self.tcx, instance);
            // The types of the callee's parameters, as its body declares them: the first one is
            // also the environment of a closure body, whose callers pass the other arguments as a
            // tuple.
            let mut params: Option<Vec<Ty>> = None;
            let mut slot = 0;
            let mut candidates = vec![];
            for (index, arg) in args.iter().enumerate() {
                let ty = arg.ty(body.locals()).unwrap();
                if let Operand::Move(place) = arg
                    && place.projection.is_empty()
                    && self.dead_after_call.contains(&place.local)
                    && (layout == ArgLayout::Locals || index == 0)
                    && slot < MAX_ARG_TAGS
                    && self.retag_kind(ty, &[]).is_some()
                    && params
                        .get_or_insert_with(|| {
                            body_without_tail_calls(self.tcx, instance).map_or(vec![], |callee| {
                                callee.arg_locals().iter().map(|decl| decl.ty).collect()
                            })
                        })
                        .get(index)
                        == Some(&ty)
                {
                    candidates.push(place.local);
                }
                slot += self.flat_paths(ty).len();
            }
            for local in candidates {
                let Some((position, parent)) =
                    block.statements.iter().enumerate().find_map(|(position, stmt)| {
                        match &stmt.kind {
                            StatementKind::Assign(lhs, Rvalue::Ref(_, kind, place))
                                if lhs.local == local
                                    && lhs.projection.is_empty()
                                    && self.ref_creates_tag(body, kind, place) =>
                            {
                                Some((position, place.clone()))
                            }
                            _ => None,
                        }
                    })
                else {
                    continue;
                };
                // Between the reborrow and the call: moves, copies and constants between locals
                // outside memory, with no retag, and statements with no effect. None accesses
                // memory, creates a tag or exposes one; anything else, a cast or a reference
                // in particular, ends the window.
                let only_moves =
                    block.statements[position + 1..].iter().all(|stmt| match &stmt.kind {
                        StatementKind::Assign(
                            lhs,
                            Rvalue::Use(operand, rustc_public::mir::WithRetag::No),
                        ) => {
                            plain(lhs)
                                && match operand {
                                    Operand::Copy(place) | Operand::Move(place) => plain(place),
                                    Operand::Constant(_) => true,
                                    Operand::RuntimeChecks(_) => false,
                                }
                        }
                        StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                            outside_memory(*local)
                        }
                        StatementKind::PlaceMention(place) => plain(place),
                        StatementKind::Nop
                        | StatementKind::FakeRead(..)
                        | StatementKind::AscribeUserType { .. }
                        | StatementKind::Coverage(_)
                        | StatementKind::ConstEvalCounter => true,
                        _ => false,
                    });
                if only_moves {
                    parents.insert(parent.local);
                    pass_through.insert(local, parent);
                }
            }
        }
        (pass_through, parents)
    }

    /// The retag of the pointer at `ptr` of kind `kind` and tag `parent`, without the new tag,
    /// when the parent's tag is held by nothing but the value retagged: a child without protector
    /// of a tag nothing else reaches allows and forbids the same accesses as its parent, since
    /// every access is then local to both or foreign to both, and the child starts with the
    /// permission of a fresh reference, which forbids nothing its parent allows. Only the read
    /// remains, which can still be undefined behavior.
    fn retag_read(
        &self,
        body: &MutableBody,
        ptr: &Place,
        kind: RetagKind,
        parent: TagValue,
        guard: Guard,
    ) -> Vec<Action> {
        let mut referent = ptr.clone();
        referent.projection.push(ProjectionElem::Deref);
        self.reborrow(body, &referent, parent, None, kind.is_shared, false, !kind.is_box, guard)
    }

    /// Whether the retag Miri performs at `path` of the value of `rvalue` repeats a parent that
    /// nothing else holds (`retag_read`): an aggregate whose operand there is a temporary of
    /// `owned_temps`, moved or copied as a whole.
    fn retag_parent_owned(&self, rvalue: &Rvalue, path: &[PathElem]) -> bool {
        let Rvalue::Aggregate(kind, operands) = rvalue else { return false };
        matches!(
            aggregate_operand(kind, operands, path),
            Some(Operand::Copy(place) | Operand::Move(place))
                if place.projection.is_empty() && self.owned_temps.contains(&place.local)
        )
    }

    /// The retags of the copy of the returned value into the caller's place, which Miri performs
    /// under the default retag mode once the function's frame is popped and before its protectors
    /// end (`return_from_current_stack_frame`, `copy_op_allow_transmute`): each reference and
    /// `Box` with the global allocator in `_0` gets a child of its tag, after a read through it.
    /// The function returns the new tags. A pointer the tracked paths leave out fails as
    /// unsupported where Miri retags it, as for a copy.
    fn return_retags(&self, body: &mut MutableBody) -> Vec<Action> {
        let place = Place::from(0);
        let ty = body.locals()[0].ty;
        let mut actions = vec![];
        // The contract machinery of a function with a footprint passes the result on; its returns
        // are not the function's (`FpContext::machinery`).
        if self.fp.machinery
            || !self.is_sized(ty)
            || !self.may_hold_retag(ty, MAX_RETAG_SEARCH_DEPTH)
        {
            return actions;
        }
        let span = body.blocks()[0].terminator.source_info.span;
        let (paths, mut untracked) = self.copy_retag_paths(&place, ty);
        if self.is_memory(&place) {
            // The tags are in shadow memory: read them all, retag, and store them back.
            let mut tags = vec![];
            let mut retagged = false;
            for suffix in paths {
                let Some((ptr, guard)) = self.path_place_from(&place, ty, &suffix) else {
                    if self.retag_kind(ty, &suffix).is_some() {
                        untracked.push(vec![]);
                    }
                    continue;
                };
                let tag = self.read_tag_before(body, TagValue::Load(ptr.clone()), &mut actions);
                match self.retag_kind(ty, &suffix) {
                    Some(kind) => {
                        let new_tag =
                            body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Mut);
                        actions.extend(self.retag(body, &ptr, kind, tag, new_tag, false, guard));
                        tags.push((suffix, TagValue::Local(new_tag)));
                        retagged = true;
                    }
                    None => tags.push((suffix, tag)),
                }
            }
            if retagged {
                self.store_tags(&place, ty, tags, &mut actions);
            }
        } else {
            for suffix in paths {
                let Some(kind) = self.retag_kind(ty, &suffix) else { continue };
                match (
                    self.tags.get(&(0, suffix.clone())).copied(),
                    self.path_place_from(&place, ty, &suffix),
                ) {
                    // Nothing but the returned value holds its tags: the read is all that is
                    // left of the retag (`retag_read`).
                    (Some(tag_local), Some((ptr, guard))) if self.ret_owned => actions.extend(
                        self.retag_read(body, &ptr, kind, TagValue::Local(tag_local), guard),
                    ),
                    (Some(tag_local), Some((ptr, guard))) => actions.extend(self.retag(
                        body,
                        &ptr,
                        kind,
                        TagValue::Local(tag_local),
                        tag_local,
                        false,
                        guard,
                    )),
                    (None, Some((_, guard))) => untracked.push(guard),
                    (_, None) => untracked.push(vec![]),
                }
            }
        }
        untracked_copy_retags(untracked, MSG_UNTRACKED_RETURN_RETAG, &mut actions);
        actions
    }

    /// The type of field `field` of variant `variant` (`None` for a struct, tuple, closure or
    /// pattern type) of `ty`.
    fn field_ty(&self, ty: Ty, variant: Option<usize>, field: usize) -> Option<Ty> {
        let internal = rustc_internal::internal(self.tcx, ty);
        let typing_env = TypingEnv::fully_monomorphized();
        let normalize = |field_ty: Unnormalized<'tcx, rustc_middle::ty::Ty<'tcx>>| {
            rustc_internal::stable(self.tcx.normalize_erasing_regions(typing_env, field_ty))
        };
        match (internal.kind(), variant) {
            (rustc_middle::ty::TyKind::Tuple(tys), None) => {
                tys.get(field).map(|field_ty| normalize(Unnormalized::new(*field_ty)))
            }
            // A union's fields are listed only through the one with bytes (`union_field`).
            (rustc_middle::ty::TyKind::Adt(def, _), None) if def.is_union() => {
                self.union_field(ty).filter(|(index, _)| *index == field).map(|(_, ty)| ty)
            }
            (rustc_middle::ty::TyKind::Adt(def, args), variant) if !def.is_union() => {
                let variant =
                    def.variants().get(rustc_abi::VariantIdx::from_usize(variant.unwrap_or(0)))?;
                let field = variant.fields.get(rustc_abi::FieldIdx::from_usize(field))?;
                Some(normalize(field.ty(self.tcx, args)))
            }
            (rustc_middle::ty::TyKind::Closure(_, args), None) => args
                .as_closure()
                .upvar_tys()
                .get(field)
                .map(|field_ty| normalize(Unnormalized::new(*field_ty))),
            (rustc_middle::ty::TyKind::Pat(inner, _), None) if field == 0 => {
                Some(normalize(Unnormalized::new(inner)))
            }
            _ => None,
        }
    }

    /// The place of the pointer at `path` inside `local` (of type `ty`), and the enum variants
    /// it is in.
    fn path_place(&self, local: Local, ty: Ty, path: &[PathElem]) -> Option<(Place, Guard)> {
        self.path_place_from(&Place::from(local), ty, path)
    }

    /// The place of the pointer at `path` inside the place `base` (of type `ty`), and the enum
    /// variants inside `base` it is in.
    fn path_place_from(&self, base: &Place, ty: Ty, path: &[PathElem]) -> Option<(Place, Guard)> {
        let local = base.local;
        let mut projection = base.projection.clone();
        let mut guard = vec![];
        let mut ty = ty;
        let mut variant = None;
        for elem in path {
            match elem {
                PathElem::Downcast(index) => {
                    let RigidTy::Adt(def, _) = ty.kind().rigid()?.clone() else { return None };
                    let idx = rustc_public::ty::VariantIdx::to_val(*index);
                    let discr = discr_as_u128(&def.discriminant_for_variant(idx));
                    guard.push((Place { local, projection: projection.clone() }, discr));
                    projection.push(ProjectionElem::Downcast(idx));
                    variant = Some(*index);
                }
                PathElem::Field(index) => {
                    ty = self.field_ty(ty, variant.take(), *index)?;
                    projection.push(ProjectionElem::Field(*index, ty));
                }
                PathElem::Index(index) => {
                    let RigidTy::Array(elem, len) = ty.kind().rigid()?.clone() else { return None };
                    let min_length = len.eval_target_usize().ok()?;
                    projection.push(ProjectionElem::ConstantIndex {
                        offset: *index as u64,
                        min_length,
                        from_end: false,
                    });
                    ty = elem;
                }
            }
        }
        Some((Place { local, projection }, guard))
    }

    /// The types along `path` inside a value of type `ty`, from `ty` to the type at `path`.
    fn path_tys(&self, ty: Ty, path: &[PathElem]) -> Option<Vec<Ty>> {
        let mut tys = vec![ty];
        let mut variant = None;
        for elem in path {
            match elem {
                PathElem::Downcast(index) => variant = Some(*index),
                PathElem::Field(index) => {
                    let next = self.field_ty(*tys.last().unwrap(), variant.take(), *index)?;
                    tys.push(next);
                }
                PathElem::Index(_) => {
                    let RigidTy::Array(elem, _) = tys.last().unwrap().kind().rigid()?.clone()
                    else {
                        return None;
                    };
                    tys.push(elem);
                }
            }
        }
        Some(tys)
    }

    /// How the pointer at `path` inside a value of type `ty` is retagged, if it is: references,
    /// and the pointer inside a `Box` with the global allocator, whose pointee type is not pinned
    /// (Miri does not retag mutable references and `Box`es to types that are not `Unpin`). Miri
    /// treats the pointer of a `Box` with any other allocator like a raw pointer: no new tag, no
    /// read and no protector, at function entry or at a copy. It keeps the tag of the pointer it
    /// was built from.
    fn retag_kind(&self, ty: Ty, path: &[PathElem]) -> Option<RetagKind> {
        let tys = self.path_tys(ty, path)?;
        // Miri does not retag inside `MaybeDangling`, `ManuallyDrop`, a coroutine or a union.
        if tys[..tys.len() - 1].iter().any(|ty| {
            let internal = rustc_internal::internal(self.tcx, *ty);
            internal.is_like_maybe_dangling() || internal.is_union()
        }) {
            return None;
        }
        let leaf = *tys.last().unwrap();
        let (pointee, kind) = if let Some(pointee) =
            leaf.kind().is_ref().then(|| leaf.kind().builtin_deref(true)).flatten()
        {
            let is_shared = pointee.mutability == Mutability::Not;
            (pointee.ty, RetagKind { is_shared, is_box: false })
        } else {
            // The raw pointer inside a `Box` with the global allocator: `Box.0: BoxRaw`,
            // `BoxRaw.0: NonNull`, `NonNull.0: pattern type`, field 0 of which is the pointer.
            // (The allocator `Global` has no fields, so no other raw pointer is four levels below
            // such a `Box`.)
            let n = tys.len();
            if n < 5 || !self.is_box_global(tys[n - 5]) || !leaf.kind().is_raw_ptr() {
                return None;
            }
            let pointee = leaf.kind().builtin_deref(true)?.ty;
            (pointee, RetagKind { is_shared: false, is_box: true })
        };
        if !kind.is_shared && !self.is_unpin(pointee) {
            return None;
        }
        Some(kind)
    }

    /// Whether the first byte of a value of type `ty` is inside a union, or an enum with several
    /// variants, of more than `LARGE_UNION_BYTES` bytes: an object of such a type forgets every
    /// stored tag where its epoch would change (`aliasing_union_object`). A layout the checks
    /// cannot read counts as one.
    fn starts_with_large_union(&self, ty: Ty) -> bool {
        let Ok(layout) = ty.layout() else { return true };
        let layout = layout.shape();
        if matches!(layout.fields, FieldsShape::Union(_))
            || matches!(layout.variants, VariantsShape::Multiple { .. })
        {
            return layout.size.bytes() > LARGE_UNION_BYTES;
        }
        match (&layout.fields, self.struct_field_tys(ty)) {
            (FieldsShape::Arbitrary { offsets }, Some(field_tys))
                if offsets.len() == field_tys.len() =>
            {
                offsets.iter().zip(field_tys).any(|(offset, field_ty)| {
                    offset.bytes() == 0 && self.starts_with_large_union(field_ty)
                })
            }
            (FieldsShape::Array { count, .. }, _) if *count > 0 => {
                let Some(RigidTy::Array(elem, _)) = ty.kind().rigid().cloned() else {
                    return layout.size.bytes() > LARGE_UNION_BYTES;
                };
                self.starts_with_large_union(elem)
            }
            // Fields the checks cannot list (a single-variant enum, a coroutine).
            (FieldsShape::Arbitrary { .. }, _) => layout.size.bytes() > LARGE_UNION_BYTES,
            _ => false,
        }
    }

    /// The bytes of a value of type `ty` that are inside an `UnsafeCell`, as a mask over its first
    /// 64 bytes, or `None` if the layout is not one the checks can describe (a single-variant enum
    /// containing an `UnsafeCell`, or one past byte 64).
    fn cell_mask(&self, ty: Ty) -> Option<u64> {
        let mut mask = 0;
        self.cell_bytes(ty, 0, &mut mask).then_some(mask)
    }

    /// Where the `UnsafeCell` bytes of a shared reference's referent of type `ty` are, or `None`
    /// if the checks cannot tell: the mask of `cell_mask` where it describes them (every cell in
    /// the first 64 bytes of a sized referent), else the referent's type's runs or its vtable
    /// (`cell_layout`).
    fn cells(&self, ty: Ty) -> Option<Cells> {
        if self.is_freeze(ty) {
            return Some(Cells::Mask(0));
        }
        if let Some(mask) = self.is_sized(ty).then(|| self.cell_mask(ty)).flatten() {
            return Some(Cells::Mask(mask));
        }
        match cell_layout(self.tcx, rustc_internal::internal(self.tcx, ty)) {
            // Cells with no bytes (`Cell<()>`): nothing to skip, but the type is not `Freeze`.
            CellLayout::Freeze => Some(Cells::Mask(0)),
            CellLayout::Runs(runs) => Some(Cells::Runs(runs)),
            CellLayout::Dyn => Some(Cells::Dyn),
            CellLayout::Unknown => None,
        }
    }

    fn cell_bytes(&self, ty: Ty, base: usize, mask: &mut u64) -> bool {
        if self.is_freeze(ty) {
            return true;
        }
        let Ok(layout) = ty.layout() else { return false };
        let layout = layout.shape();
        let internal = rustc_internal::internal(self.tcx, ty);
        if let rustc_middle::ty::TyKind::Adt(def, _) = internal.kind()
            && def.is_unsafe_cell()
        {
            let end = base + layout.size.bytes();
            if end > 64 {
                return false;
            }
            for byte in base..end {
                *mask |= 1 << byte;
            }
            return true;
        }
        // Miri does not read memory to find which variant a value is in: it treats a union, or
        // an enum with several variants, that contains an `UnsafeCell` as one `UnsafeCell`
        // (`visit_freeze_sensitive`).
        if matches!(layout.fields, FieldsShape::Union(_))
            || matches!(layout.variants, VariantsShape::Multiple { .. })
        {
            let end = base + layout.size.bytes();
            if end > 64 {
                return false;
            }
            for byte in base..end {
                *mask |= 1 << byte;
            }
            return true;
        }
        match (&layout.fields, self.struct_field_tys(ty)) {
            (FieldsShape::Arbitrary { offsets }, Some(field_tys))
                if offsets.len() == field_tys.len() =>
            {
                offsets.iter().zip(field_tys).all(|(offset, field_ty)| {
                    self.cell_bytes(field_ty, base + offset.bytes(), mask)
                })
            }
            (FieldsShape::Array { stride, count }, _) => {
                let RigidTy::Array(elem, _) = ty.kind().rigid().unwrap().clone() else {
                    return false;
                };
                (0..*count as usize)
                    .all(|index| self.cell_bytes(elem, base + index * stride.bytes(), mask))
            }
            _ => false,
        }
    }

    /// The one field of the union `ty` that has bytes (its index and type), if it has exactly
    /// one: `MaybeUninit<T>`'s `value`, or a union of a single field. Every write to the union's
    /// bytes then writes that field (its other fields are zero-sized), so its pointers are
    /// tracked by their paths through it, as a struct's. Miri retags nothing inside a union
    /// (`retag_kind`). A union with more fields that have bytes may hold the bytes of one field
    /// read as another, whose pointers no path follows: it holds no tracked pointer.
    fn union_field(&self, ty: Ty) -> Option<(usize, Ty)> {
        let internal = rustc_internal::internal(self.tcx, ty);
        let rustc_middle::ty::TyKind::Adt(def, args) = internal.kind() else { return None };
        if !def.is_union() {
            return None;
        }
        let typing_env = TypingEnv::fully_monomorphized();
        let mut sized = None;
        for (index, field) in def.non_enum_variant().fields.iter().enumerate() {
            let field_ty = rustc_internal::stable(
                self.tcx.normalize_erasing_regions(typing_env, field.ty(self.tcx, args)),
            );
            let Ok(layout) = field_ty.layout() else { return None };
            if layout.shape().size.bytes() == 0 {
                continue;
            }
            if sized.is_some() {
                return None;
            }
            sized = Some((index, field_ty));
        }
        sized
    }

    /// The field types of a struct, tuple or closure type.
    fn struct_field_tys(&self, ty: Ty) -> Option<Vec<Ty>> {
        let internal = rustc_internal::internal(self.tcx, ty);
        let typing_env = TypingEnv::fully_monomorphized();
        let normalize = |field_ty: Unnormalized<'tcx, rustc_middle::ty::Ty<'tcx>>| {
            rustc_internal::stable(self.tcx.normalize_erasing_regions(typing_env, field_ty))
        };
        match internal.kind() {
            rustc_middle::ty::TyKind::Tuple(tys) => {
                Some(tys.iter().map(|field_ty| normalize(Unnormalized::new(field_ty))).collect())
            }
            rustc_middle::ty::TyKind::Adt(def, args) if def.is_struct() => Some(
                def.non_enum_variant()
                    .fields
                    .iter()
                    .map(|field| normalize(field.ty(self.tcx, args)))
                    .collect(),
            ),
            rustc_middle::ty::TyKind::Closure(_, args) => Some(
                args.as_closure()
                    .upvar_tys()
                    .iter()
                    .map(|field_ty| normalize(Unnormalized::new(field_ty)))
                    .collect(),
            ),
            _ => None,
        }
    }

    /// The paths to the pointers inside a value of type `ty`, in the order in which calls pass
    /// their tags. The caller and the callee compute it from the same type.
    fn flat_paths(&self, ty: Ty) -> Vec<Vec<PathElem>> {
        let mut paths = vec![];
        self.pointer_paths(
            ty,
            vec![],
            MAX_PATH_DEPTH,
            MAX_PATHS_PER_LOCAL,
            &mut paths,
            &mut vec![],
        );
        paths
    }

    /// The slot of each pointer in the arguments of the instrumented function: its index in the
    /// list of tags its callers pass, which concatenates the `flat_paths` of each argument they
    /// pass. For a closure body (`ArgLayout::Tupled`) that list holds the environment's paths, then
    /// those of the tuple of the other arguments. The walk of the tuple spends one level of
    /// `MAX_PATH_DEPTH` on the tuple, so it can leave out a pointer that the walk of its argument
    /// local tracks: such a pointer has no slot, and every other pointer has the slot its callers
    /// fill. A pointer with no slot, or one at `MAX_ARG_TAGS` or past it, gets no tag from the
    /// caller.
    fn arg_slots(&self, body: &MutableBody) -> HashMap<PathKey, usize> {
        let ty = |local: Local| body.locals()[local].ty;
        let mut slots: Vec<PathKey> = vec![];
        let own_roots = match self.arg_layout {
            ArgLayout::Locals => body.arg_count(),
            ArgLayout::Tupled | ArgLayout::EnvOnly => body.arg_count().min(1),
        };
        for local in 1..=own_roots {
            slots.extend(self.flat_paths(ty(local)).into_iter().map(|path| (local, path)));
        }
        if self.arg_layout == ArgLayout::Tupled {
            let fields: Vec<Ty> = (2..=body.arg_count()).map(ty).collect();
            for path in self.flat_paths(Ty::new_tuple(&fields)) {
                // A tuple is not a pointer: every path into it starts with a field.
                let Some((PathElem::Field(field), rest)) = path.split_first() else {
                    unreachable!("path {path:?} into the tuple of a closure's arguments")
                };
                slots.push((2 + field, rest.to_vec()));
            }
        }
        slots.into_iter().enumerate().map(|(index, key)| (key, index)).collect()
    }

    /// The tag of the pointer at `path` inside the value of `operand`.
    fn operand_subtag(&self, operand: &Operand, path: &[PathElem]) -> TagValue {
        if path.is_empty() {
            return self.operand_tag(operand);
        }
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.place_ptr_tag(place, path),
            Operand::Constant(constant) => self.const_subtag(constant, path),
            Operand::RuntimeChecks(_) => TagValue::Const(UNKNOWN_TAG),
        }
    }

    /// The tag of the pointer at `path` inside the value of the constant `constant`: like a
    /// constant pointer (`operand_tag`), the root tag of the allocation it points to, which is
    /// the tag Miri gives every pointer of a constant (`adjust_alloc_root_pointer`), if the
    /// constant's bytes there hold a pointer with provenance; otherwise (an integer, or an offset
    /// the checks cannot compute) the unknown tag.
    fn const_subtag(&self, constant: &ConstOperand, path: &[PathElem]) -> TagValue {
        let unknown = TagValue::Const(UNKNOWN_TAG);
        let ConstantKind::Allocated(alloc) = constant.const_.kind() else { return unknown };
        let Some(offset) = self.path_offset(constant.const_.ty(), path) else { return unknown };
        if alloc.provenance.ptrs.iter().any(|(at, _)| *at as u64 == offset) {
            TagValue::Const(ROOT_TAG)
        } else {
            unknown
        }
    }

    /// The offset of the pointer at `path` inside a value of type `ty`, if its layout is known.
    fn path_offset(&self, ty: Ty, path: &[PathElem]) -> Option<u64> {
        let typing_env = TypingEnv::fully_monomorphized();
        let cx = rustc_middle::ty::layout::LayoutCx::new(self.tcx, typing_env);
        let internal = rustc_internal::internal(self.tcx, ty);
        let mut layout = self.tcx.layout_of(typing_env.as_query_input(internal)).ok()?;
        let mut offset = 0;
        for elem in path {
            match elem {
                PathElem::Field(index) => {
                    if *index >= layout.fields.count() {
                        return None;
                    }
                    offset += layout.fields.offset(*index).bytes();
                    layout = layout.field(&cx, *index);
                }
                PathElem::Downcast(variant) => {
                    layout = layout.for_variant(&cx, rustc_abi::VariantIdx::from_usize(*variant));
                }
                PathElem::Index(index) => match layout.fields {
                    rustc_abi::FieldsShape::Array { stride, count } if (*index as u64) < count => {
                        offset += stride.bytes() * *index as u64;
                        layout = layout.field(&cx, 0);
                    }
                    _ => return None,
                },
            }
        }
        Some(offset)
    }

    /// The tag that the pointer at `suffix` inside the value of `rvalue`, of type `ty`, has.
    fn rvalue_subtag(&self, rvalue: &Rvalue, ty: Ty, suffix: &[PathElem]) -> TagValue {
        let unknown = TagValue::Const(UNKNOWN_TAG);
        match rvalue {
            // A cast to a newtype around a single pointer, such as `NonNull`, keeps the
            // provenance of the pointer it casts; so does unsizing a `Box`.
            Rvalue::Cast(
                CastKind::Transmute
                | CastKind::PtrToPtr
                | CastKind::Subtype
                | CastKind::PointerCoercion(PointerCoercion::Unsize),
                operand,
                _,
            ) if self.flat_paths(ty).as_slice() == [suffix.to_vec()] => self.operand_tag(operand),
            Rvalue::Use(Operand::Copy(place) | Operand::Move(place), _) => {
                self.place_ptr_tag(place, suffix)
            }
            Rvalue::Use(Operand::Constant(constant), _) => self.const_subtag(constant, suffix),
            Rvalue::Aggregate(kind, operands) => {
                let rest = match (kind, suffix) {
                    (AggregateKind::Adt(def, variant, ..), [PathElem::Downcast(v), rest @ ..])
                        if def.kind() == AdtKind::Enum && variant.to_index() == *v =>
                    {
                        rest
                    }
                    (AggregateKind::Adt(def, ..), rest) if def.kind() == AdtKind::Struct => rest,
                    // A union's one operand is its active field: the paths through its other
                    // fields (zero-sized, see `union_field`) hold no pointer.
                    (
                        AggregateKind::Adt(def, _, _, _, Some(active)),
                        [PathElem::Field(index), rest @ ..],
                    ) if def.kind() == AdtKind::Union => {
                        if *index != *active {
                            return unknown;
                        }
                        return match &operands[0] {
                            operand if rest.is_empty() => self.operand_tag(operand),
                            Operand::Copy(place) | Operand::Move(place) => {
                                self.place_ptr_tag(place, rest)
                            }
                            Operand::Constant(constant) => self.const_subtag(constant, rest),
                            Operand::RuntimeChecks(_) => unknown,
                        };
                    }
                    (AggregateKind::Tuple | AggregateKind::Closure(..), rest) => rest,
                    (AggregateKind::Array(_), [PathElem::Index(index), rest @ ..]) => {
                        return match &operands[*index] {
                            operand if rest.is_empty() => self.operand_tag(operand),
                            Operand::Copy(place) | Operand::Move(place) => {
                                self.place_ptr_tag(place, rest)
                            }
                            Operand::Constant(constant) => self.const_subtag(constant, rest),
                            Operand::RuntimeChecks(_) => unknown,
                        };
                    }
                    _ => return unknown,
                };
                let [PathElem::Field(index), rest @ ..] = rest else { return unknown };
                match &operands[*index] {
                    operand if rest.is_empty() => self.operand_tag(operand),
                    Operand::Copy(place) | Operand::Move(place) => self.place_ptr_tag(place, rest),
                    Operand::Constant(constant) => self.const_subtag(constant, rest),
                    Operand::RuntimeChecks(_) => unknown,
                }
            }
            Rvalue::Repeat(operand, _) => match suffix {
                [PathElem::Index(_)] => self.operand_tag(operand),
                [PathElem::Index(_), rest @ ..] => self.operand_subtag(operand, rest),
                _ => unknown,
            },
            _ => unknown,
        }
    }

    /// The tag locals of the pointers strictly inside the place `place`.
    fn inner_tags(&self, place: &Place) -> Vec<(Vec<PathElem>, Local)> {
        let Some((local, path)) = path_key(place) else { return vec![] };
        let mut inner: Vec<_> = self
            .tags
            .iter()
            .filter(|((key_local, key_path), _)| {
                *key_local == local && key_path.len() > path.len() && key_path.starts_with(&path)
            })
            .map(|((_, key_path), tag)| (key_path[path.len()..].to_vec(), *tag))
            .collect();
        inner.sort();
        inner
    }

    /// The tag of the pointer an operand evaluates to: a pointer, or a newtype around one such
    /// as `NonNull` or `Box`.
    fn operand_tag(&self, operand: &Operand) -> TagValue {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => {
                let mut suffix = vec![];
                if let Ok(ty) = place.ty(&self.locals)
                    && !is_pointer(ty)
                    && let [inner] = self.flat_paths(ty).as_slice()
                {
                    suffix.extend_from_slice(inner);
                }
                self.place_ptr_tag(place, &suffix)
            }
            // A constant pointer points to a static or a promoted constant, whose only
            // tag is its root.
            Operand::Constant(_) => TagValue::Const(ROOT_TAG),
            Operand::RuntimeChecks(_) => TagValue::Const(UNKNOWN_TAG),
        }
    }

    /// The tag local of `place`, if it is a pointer with a tag local.
    fn dest_tag(&self, place: &Place) -> Option<Local> {
        path_key(place).and_then(|key| self.tags.get(&key).copied())
    }

    fn read(&self, body: &MutableBody, place: &Place, actions: &mut Vec<Action>) {
        if let Some(tag) = self.place_tag(body, place) {
            actions.push(Action::Access {
                place: place.clone(),
                tag,
                is_write: false,
                guard: vec![],
            });
        }
    }

    /// The ungated mode's escape bit at a copy of bytes from `ptr` (`Action::FpEscapeIdata`).
    fn escape_idata(&self, ptr: &Operand, actions: &mut Vec<Action>) {
        if self.pass.footprints_ungated {
            actions.push(Action::FpEscapeIdata { ptr: ptr.clone() });
        }
    }

    fn write(&self, body: &MutableBody, place: &Place, actions: &mut Vec<Action>) {
        if let Some(tag) = self.place_tag(body, place) {
            actions.push(Action::Access {
                place: place.clone(),
                tag,
                is_write: true,
                guard: vec![],
            });
        }
    }

    /// The reads that evaluating `place` performs before anything accesses it, in Miri's order
    /// (rustc_const_eval's `eval_place` and `project`): each `Deref` loads the pointer it goes
    /// through, and each `Index` reads its index local. When the value loaded is in memory (a
    /// local whose address is taken, or a place behind a pointer), the load is a read through the
    /// tag of that memory, which other tags of it see as a foreign read. Miri performs these
    /// reads even if the place is then not accessed (`&raw`, `PlaceMention`) or is zero-sized.
    /// `Derefer` makes a pointer loaded from memory a separate `copy (*p)` (`**pp`), whose own
    /// evaluation loads `p` here: nested dereferences are not exempt.
    fn eval_place(&self, body: &MutableBody, place: &Place, actions: &mut Vec<Action>) {
        for (index, elem) in place.projection.iter().enumerate() {
            let loaded = match elem {
                ProjectionElem::Deref => {
                    Place { local: place.local, projection: place.projection[..index].to_vec() }
                }
                ProjectionElem::Index(local) => Place::from(*local),
                _ => continue,
            };
            self.read(body, &loaded, actions);
        }
    }

    /// The reads of evaluating `operand`: its place's evaluation (`eval_place`), then the read of
    /// the place.
    fn read_operand(&self, body: &MutableBody, operand: &Operand, actions: &mut Vec<Action>) {
        // A constant that may hold a union carries the pointers of its allocation into whatever
        // holds its value next, which need not be memory (a call's argument, a returned value):
        // the escape bit is set where it may hold one, as the stores of a union value set it.
        if let Operand::Constant(constant) = operand
            && self.pass.footprints_ungated
            && self.may_hold_union(constant.const_.ty(), MAX_RETAG_SEARCH_DEPTH)
            && self.const_may_carry(constant)
        {
            actions.push(Action::FpEscapeUnknown { frame: false });
        }
        if let Operand::Copy(place) | Operand::Move(place) = operand {
            self.eval_place(body, place, actions);
            self.read(body, place, actions);
            // The ungated mode's escape bit: the copy of a value that holds a union, read behind
            // a pointer (a global's memory is behind one), keeps the bytes of the union, pointers
            // included (`Action::FpEscapeIdataPlace`). Not in `read`, which reborrows use too,
            // and which leaves the access last for them to adjust.
            if self.pass.footprints_ungated
                && place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref))
                && place
                    .ty(body.locals())
                    .is_ok_and(|ty| self.may_hold_union(ty, MAX_RETAG_SEARCH_DEPTH))
            {
                actions.push(Action::FpEscapeIdataPlace { place: place.clone() });
            }
        }
    }

    /// Whether evaluating `operand` may read memory that `lhs` covers: it reads a checked place,
    /// unless both places are parts of distinct locals.
    fn may_read_from(&self, body: &MutableBody, operand: &Operand, lhs: &Place) -> bool {
        let (Operand::Copy(place) | Operand::Move(place)) = operand else { return false };
        let derefs = |place: &Place| {
            place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref))
        };
        self.place_tag(body, place).is_some()
            && (derefs(place) || derefs(lhs) || place.local == lhs.local)
    }

    /// Whether writing `lhs` may change which location `operand` reads: its place indexes with a
    /// local, or dereferences a pointer, that the write may overwrite. Through a pointer, `lhs`
    /// can only reach locals whose address is taken; without one, only `lhs.local`. A pointer
    /// loaded from memory (a dereference after the first) may be overwritten.
    fn address_may_change(&self, operand: &Operand, lhs: &Place) -> bool {
        let (Operand::Copy(place) | Operand::Move(place)) = operand else { return false };
        let derefs = |projection: &[ProjectionElem]| {
            projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref))
        };
        let written = |local: &Local| {
            if derefs(&lhs.projection) {
                self.address_taken.contains(local)
            } else {
                *local == lhs.local
            }
        };
        place.projection.iter().enumerate().any(|(index, elem)| match elem {
            ProjectionElem::Index(local) => written(local),
            ProjectionElem::Deref => written(&place.local) || derefs(&place.projection[..index]),
            _ => false,
        })
    }

    /// The accesses of `lhs = kind(operands)` (`lhs` accessed through `tag`) when an operand may
    /// be read from `lhs`'s memory, in the order Miri performs them (`write_aggregate` in
    /// rustc_const_eval's `interpret/step.rs`): a union is first written whole (`write_uninit`);
    /// then, for each field in order, its operand is read and the field written; the
    /// discriminant is written last. Writing the whole value after reading every operand, as
    /// for other rvalues, would miss a read through a tag that an earlier write of the same
    /// statement disabled. The bytes outside the fields (the tag, and the padding Miri does not
    /// write) are written after the fields, as before. If the layout of the fields is not known,
    /// the statement is unsupported. It is also unsupported if an earlier write may change where
    /// a later operand reads: the reads are checked before the statement, at the locations the
    /// operands have then.
    #[allow(clippy::too_many_arguments)]
    fn aggregate_in_place(
        &self,
        body: &MutableBody,
        lhs: &Place,
        lhs_ty: Ty,
        tag: TagValue,
        kind: &AggregateKind,
        operands: &[Operand],
        actions: &mut Vec<Action>,
    ) {
        let Some((size, fields)) = aggregate_fields(lhs_ty, kind, operands, body.locals()) else {
            for operand in operands {
                self.read_operand(body, operand, actions);
            }
            actions.push(Action::Unsupported {
                msg: "Kani's aliasing checks cannot check an aggregate assignment whose operands \
                      may overlap its destination, with an unknown layout"
                    .to_string(),
            });
            self.write(body, lhs, actions);
            return;
        };
        let write_bytes = |offset: u64, size: u64, actions: &mut Vec<Action>| {
            if size > 0 {
                actions.push(Action::AccessBytes {
                    place: lhs.clone(),
                    offset,
                    size,
                    tag: tag.clone(),
                    is_write: true,
                });
            }
        };
        let is_union = matches!(lhs_ty.kind(), TyKind::RigidTy(RigidTy::Adt(def, _))
            if def.kind() == AdtKind::Union);
        // Miri reads each operand after writing the fields before it (and the whole union).
        if operands.iter().enumerate().any(|(index, operand)| {
            (index > 0 || is_union) && self.address_may_change(operand, lhs)
        }) {
            actions.push(Action::Unsupported {
                msg: "Kani's aliasing checks cannot check an aggregate assignment where writing a \
                      field may change the place a later operand reads"
                    .to_string(),
            });
        }
        if is_union {
            self.write(body, lhs, actions);
        }
        for (operand, &(offset, field_size)) in operands.iter().zip(&fields) {
            self.read_operand(body, operand, actions);
            write_bytes(offset, field_size, actions);
        }
        if !is_union {
            let mut covered = fields;
            covered.sort_unstable();
            let mut next = 0;
            for (offset, field_size) in covered {
                if offset > next {
                    write_bytes(next, offset - next, actions);
                }
                next = next.max(offset + field_size);
            }
            if size > next {
                write_bytes(next, size - next, actions);
            }
        }
    }

    /// The instrumentation of a retag of the pointer at `ptr` (a reference, or the pointer inside
    /// a `Box`), tagged `parent`, whose new tag goes to `dest`.
    #[allow(clippy::too_many_arguments)]
    fn retag(
        &self,
        body: &MutableBody,
        ptr: &Place,
        kind: RetagKind,
        parent: TagValue,
        dest: Local,
        is_protected: bool,
        guard: Guard,
    ) -> Vec<Action> {
        let mut referent = ptr.clone();
        referent.projection.push(ProjectionElem::Deref);
        self.reborrow(
            body,
            &referent,
            parent,
            Some(dest),
            kind.is_shared,
            is_protected,
            !kind.is_box,
            guard,
        )
    }

    /// The instrumentation of a reborrow of `place`, reached through a pointer tagged `parent`,
    /// whose tag goes to `dest`.
    #[allow(clippy::too_many_arguments)]
    fn reborrow(
        &self,
        body: &MutableBody,
        place: &Place,
        parent: TagValue,
        dest: Option<Local>,
        is_shared: bool,
        is_protected: bool,
        is_strong: bool,
        guard: Guard,
    ) -> Vec<Action> {
        let ty = place.ty(body.locals()).unwrap();
        let mut actions = vec![];
        let cells = if !is_shared {
            // A mutable reference or `Box` whose cells are not a mask: treating the cell's bytes
            // like the others only rejects more programs.
            match self.is_sized(ty).then(|| self.cell_mask(ty)).flatten() {
                Some(mask) if !self.is_freeze(ty) => Cells::Mask(mask),
                _ => Cells::Mask(0),
            }
        } else if let Some(cells) = self.cells(ty) {
            cells
        } else {
            // Whether the tracked byte is inside an `UnsafeCell` decides both whether creating
            // the reference reads it and the new tag's permission (and protector) there, and the
            // checks do not know the layout of the cells. If the reference covers the tracked
            // byte, creating it fails as unsupported. Otherwise its creation neither reads nor
            // protects that byte, and every access through the unknown tag it gets fails as
            // unsupported where it reaches the byte.
            actions.push(Action::UnmodeledRetag { place: place.clone(), guard });
            if let Some(tag_local) = dest {
                actions.push(Action::SetTag { tag_local, value: TagValue::Const(UNKNOWN_TAG) });
            }
            return actions;
        };
        // Creating a reference reads the referenced memory, except a shared reference's cells.
        if is_shared && !cells.is_none() {
            actions.push(Action::ReadOutsideCells {
                place: place.clone(),
                tag: parent.clone(),
                cells: cells.clone(),
                guard: guard.clone(),
            });
        } else {
            self.read(body, place, &mut actions);
            if let Some(Action::Access { tag, guard: access_guard, .. }) = actions.last_mut() {
                *tag = parent.clone();
                *access_guard = guard.clone();
            }
        }
        if let Some(tag_local) = dest {
            actions.push(Action::NewBorrow {
                tag_local,
                place: place.clone(),
                parent,
                cells,
                is_shared,
                is_protected,
                is_strong,
                guard,
            });
        }
        actions
    }

    /// The protectors Miri puts on the places it passes in place to the callee of a call
    /// (`protect_in_place_function_argument`, which rustc_const_eval's `init_stack_frame` in
    /// `interpret/call.rs` calls for each argument passed in place and for the caller's return
    /// place): each `move` argument whose place is in memory and the destination if it is in
    /// memory. For each, Miri reborrows the place through its tag with a strong protector,
    /// Reserved inside and outside the place whatever its cells (Miri's `tb_protect_place`), then
    /// writes it (its `write_uninit`, which makes the new tag Active): the callee works on its own
    /// copy of the argument and writes its own return place, and no other pointer may access these
    /// places until the callee's frame ends, which ends the protectors.
    ///
    /// A place behind a pointer is in memory. A place of a local is protected where another
    /// access can see the protection: where a pointer may reach the local (`reached`, from
    /// `reached_locals_at_calls`), or where it overlaps another place passed in place to the call
    /// (`in_place_overlapping`). Elsewhere Miri may have the local in memory too, but no pointer
    /// other than the protection's own reaches it: the protection changes nothing another access
    /// sees. Appends the protections to `before` (after the argument reads, which are Miri's
    /// copies of the arguments) and returns the new tags, whose protectors end where the call
    /// returns, before its destination is written.
    fn in_place_protections(
        &self,
        body: &mut MutableBody,
        func: &Operand,
        args: &[Operand],
        destination: &Place,
        reached: &HashSet<Local>,
        before: &mut Vec<Action>,
    ) -> Vec<Local> {
        let Some((moves, destination)) = in_place_candidates(body, func, args, destination) else {
            return vec![];
        };
        let overlapping = in_place_overlapping(body, &moves, destination);
        let span = body.blocks()[0].terminator.source_info.span;
        let mut tags = vec![];
        for place in moves.into_iter().chain(std::iter::once(destination)) {
            let ty = place.ty(body.locals()).unwrap();
            // A zero-sized place has no bytes to protect.
            if self.is_sized(ty) && ty.layout().is_ok_and(|layout| layout.shape().size.bytes() == 0)
            {
                continue;
            }
            let parent = if has_deref(place) {
                let Some(parent) = self.place_tag(body, place) else { continue };
                parent
            } else if reached.contains(&place.local) || overlapping.contains(&place.local) {
                // The local's allocation's root, as for a drop (`TerminatorKind::Drop`).
                TagValue::Const(ROOT_TAG)
            } else {
                continue;
            };
            let tag_local = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Mut);
            // The reborrow reads the place through its parent, which `reborrow` leaves out for a
            // local whose accesses are not otherwise checked (one only dropped in place).
            if self.place_tag(body, place).is_none() {
                before.push(Action::Access {
                    place: place.clone(),
                    tag: parent.clone(),
                    is_write: false,
                    guard: vec![],
                });
            }
            before.extend(self.reborrow(
                body,
                place,
                parent,
                Some(tag_local),
                false,
                true,
                true,
                vec![],
            ));
            before.push(Action::Access {
                place: place.clone(),
                tag: TagValue::Local(tag_local),
                is_write: true,
                guard: vec![],
            });
            tags.push(tag_local);
        }
        tags
    }

    /// What the caller knows of the types its callee declares, for the retags Miri performs at the
    /// caller's types (`caller_type_retags`, `caller_return_retags`): `Some(Some(abi))` for a
    /// direct call of a function with a body, whose parameter and return types `abi` gives;
    /// `Some(None)` for a call through a function pointer, whose callee may declare other types
    /// than the pointer's (a transmuted function pointer); `None` where neither applies: a call
    /// through `dyn`, whose receiver Miri passes as a raw pointer and whose other types are the
    /// trait method's on both sides, an intrinsic, a foreign function or one of Kani's.
    fn callee_declared_types(&self, body: &MutableBody, func: &Operand) -> Option<Option<FnAbi>> {
        if is_fn_ptr(func.ty(body.locals()).unwrap()) {
            return Some(None);
        }
        let instance = direct_callee(body, func)?;
        if instance.is_foreign_item() || KaniFunction::try_from(instance).is_ok() {
            return None;
        }
        Some(Some(instance.fn_abi().ok()?))
    }

    /// The retags at the caller's type of the references and `Box`es in a call's destination,
    /// where the callee may declare another return type: Miri copies the returned value into the
    /// caller's place once the callee's frame is popped (`return_from_current_stack_frame`,
    /// `copy_op_allow_transmute`), validating it at the callee's return type, which the callee's
    /// own return retags model (`return_retags`), then at the caller's type when the two differ,
    /// retagging it again under the default mode, with no protector. Only for a call through a
    /// function pointer (a `fn() -> *mut u8` transmuted to `fn() -> &'static mut u8` returns a raw
    /// pointer that the caller then holds as a reference) and for a direct call whose callee
    /// declares another return type (`callee_declared_types`). Where a function pointer's callee
    /// declares the same type, this retag repeats the callee's: the callee's new tag is held by
    /// nothing but the returned value, which then holds the child instead, a child without
    /// protector of a tag nothing else reaches, which allows and forbids the same accesses.
    /// `tags` are the destination's tags after the call: the tag local of each of its pointers
    /// (by path), which each retag replaces with its new tag. A pointer the tracked paths leave
    /// out, or one without a tag local, fails as unsupported where Miri retags it, as for the
    /// return retags; so does one past the first `MAX_RET_TAGS` pointers of the value, whose tag
    /// the call does not pass back (`MSG_RETURN_TAG_LIMIT`).
    fn caller_return_retags(
        &self,
        body: &mut MutableBody,
        func: &Operand,
        destination: &Place,
        tags: &[(Vec<PathElem>, Local)],
        after: &mut Vec<Action>,
    ) {
        let dest_ty = destination.ty(body.locals()).unwrap();
        let Some(abi) = self.callee_declared_types(body, func) else { return };
        if abi.is_some_and(|abi| abi.ret.ty == dest_ty)
            || !self.is_sized(dest_ty)
            || !self.may_hold_retag(dest_ty, MAX_RETAG_SEARCH_DEPTH)
        {
            return;
        }
        let (paths, mut untracked) = self.copy_retag_paths(destination, dest_ty);
        // A call passes back the tags of the first `MAX_RET_TAGS` pointers it returns, in the
        // order of `flat_paths`, which is that of `paths`: a reference or `Box` past them has no
        // tag (the unknown one if the destination is not in memory), and fails closed with a
        // message that names the limit.
        let mut past_limit = vec![];
        for (index, path) in paths.into_iter().enumerate() {
            let Some(kind) = self.retag_kind(dest_ty, &path) else { continue };
            if index >= MAX_RET_TAGS {
                match self.path_place_from(destination, dest_ty, &path) {
                    Some((_, guard)) => past_limit.push(guard),
                    None => untracked.push(vec![]),
                }
                continue;
            }
            let tag_local =
                tags.iter().find(|(tag_path, _)| *tag_path == path).map(|(_, local)| *local);
            match (tag_local, self.path_place_from(destination, dest_ty, &path)) {
                (Some(tag_local), Some((ptr, guard))) => after.extend(self.retag(
                    body,
                    &ptr,
                    kind,
                    TagValue::Local(tag_local),
                    tag_local,
                    false,
                    guard,
                )),
                (None, Some((_, guard))) => untracked.push(guard),
                (_, None) => untracked.push(vec![]),
            }
        }
        untracked_copy_retags(untracked, MSG_UNTRACKED_RETURN_RETAG, after);
        untracked_copy_retags(past_limit, MSG_RETURN_TAG_LIMIT, after);
    }

    /// The retags at the caller's type of the arguments that the callee declares at another type.
    /// Miri passes each argument by a typed copy into the callee's parameter, which it validates
    /// at both types when they differ, retagging the references and `Box`es in it at each, with
    /// protectors since the copy is the function entry's (`copy_op_allow_transmute` in
    /// rustc_const_eval's `pass_argument`, `RetagMode::FnEntry` in `init_stack_frame`). The callee
    /// then retags the result at its own type (`entry_retags`). Types differ where rustc calls a
    /// body at another receiver type, "the same at codegen time": `FnMut::call_mut` of a closure
    /// that is `Fn` calls the closure's body, which takes `&Self`, with a `&mut Self`; so does
    /// `AsyncFnMut::async_call_mut` of an async closure that is `AsyncFn`, and `FnMut::call_mut`
    /// of an async closure, whose shim takes `&Self` (`resolve_closure`, `resolve_instance` in
    /// rustc_ty_utils). Each such retag is protected while the callee runs, like the protections
    /// of the places passed in place, and passed to the callee in place of the argument's tag.
    /// Returns, for each, the argument's index, the pointer's path in it and the new tag's local.
    /// A call through `dyn` passes Miri a raw pointer to the receiver instead (`init_fn_call`),
    /// which it does not retag. A call through a function pointer names no callee here, and its
    /// callee may declare other types than the pointer's (a transmuted function pointer), so
    /// every argument for a parameter of the pointer's type is retagged at the caller's type (not
    /// the varargs of a C-variadic function). Where the callee declares the same type,
    /// its entry retag then repeats this one, which changes no verdict: the two tags have the
    /// initial state and the protector of Miri's one tag, every access the callee makes is a
    /// child access of both, every other access a foreign access of both, and the second end of
    /// a protector repeats the first one's foreign access, which changes nothing more.
    fn caller_type_retags(
        &self,
        body: &mut MutableBody,
        func: &Operand,
        args: &[Operand],
        before: &mut Vec<Action>,
    ) -> Vec<(usize, Vec<PathElem>, Local)> {
        let Some(abi) = self.callee_declared_types(body, func) else { return vec![] };
        let sig = func.ty(body.locals()).ok().and_then(|ty| ty.kind().fn_sig());
        let is_rust_call = sig.as_ref().is_some_and(|sig| sig.value.abi == Abi::RustCall);
        // The arguments of a rust-call function after the first are one tuple, which the
        // callee spreads: they have the types the trait's signature gives both sides. The varargs
        // of a C-variadic function come after its fixed parameters, and Miri moves them into
        // the callee's `VaList` without retags (`allocate_varargs`, under `RetagMode::None`):
        // only the parameters that a function pointer's type declares are retagged, as a direct
        // call stops at the callee's (below).
        let compared = if is_rust_call && abi.is_some() {
            1
        } else if abi.is_none() {
            sig.map_or(args.len(), |sig| sig.value.inputs().len().min(args.len()))
        } else {
            args.len()
        };
        let span = body.blocks()[0].terminator.source_info.span;
        let mut retags = vec![];
        for (index, arg) in args.iter().enumerate().take(compared) {
            let caller_ty = arg.ty(body.locals()).unwrap();
            if let Some(abi) = &abi {
                let Some(callee_ty) = abi.args.get(index).map(|arg_abi| arg_abi.ty) else { break };
                if caller_ty == callee_ty {
                    continue;
                }
            }
            let place = match arg {
                Operand::Copy(place) | Operand::Move(place) => Some(place),
                Operand::Constant(_) | Operand::RuntimeChecks(_) => None,
            };
            // Miri retags the pointers that the tracked paths leave out (past `MAX_PATH_DEPTH` or
            // `MAX_PATHS_PER_LOCAL`) too: each fails as unsupported where Miri retags it, as at a
            // function's entry (`entry_retags`, `untracked_retags`). Without its protector, a
            // write through another pointer while the callee runs would go unchecked.
            let (paths, untracked) = match place {
                Some(place) => self.copy_retag_paths(place, caller_ty),
                None => (self.flat_paths(caller_ty), vec![]),
            };
            untracked_copy_retags(untracked, MSG_UNTRACKED_RETAG, before);
            let retagged: Vec<(Vec<PathElem>, RetagKind)> = paths
                .into_iter()
                .filter_map(|path| self.retag_kind(caller_ty, &path).map(|kind| (path, kind)))
                .collect();
            let Some(place) = place else {
                // A constant holds no pointer whose tag the checks track.
                if !retagged.is_empty() || !self.flat_paths_complete(caller_ty) {
                    before.push(Action::Unsupported { msg: MSG_CALLER_TYPE_RETAG.to_string() });
                }
                continue;
            };
            for (path, kind) in retagged {
                let Some((ptr, guard)) = self.path_place_from(place, caller_ty, &path) else {
                    before.push(Action::Unsupported { msg: MSG_CALLER_TYPE_RETAG.to_string() });
                    continue;
                };
                let mut pointee = ptr.clone();
                pointee.projection.push(ProjectionElem::Deref);
                // A zero-sized pointee has no bytes to retag.
                let pointee_ty = pointee.ty(body.locals()).unwrap();
                if self.is_sized(pointee_ty)
                    && pointee_ty.layout().is_ok_and(|layout| layout.shape().size.bytes() == 0)
                {
                    continue;
                }
                let parent = self.operand_subtag(arg, &path);
                let tag_local = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Mut);
                before.extend(self.retag(body, &ptr, kind, parent, tag_local, true, guard));
                retags.push((index, path, tag_local));
            }
        }
        retags
    }

    /// An access to `count` (or one) values at the pointer `ptr` evaluates to.
    fn access_count(
        &self,
        body: &MutableBody,
        ptr: &Operand,
        count: Option<&Operand>,
        is_write: bool,
        actions: &mut Vec<Action>,
    ) {
        let ptr_ty = ptr.ty(body.locals()).unwrap();
        let Some(elem) = ptr_ty.kind().builtin_deref(true).map(|pointee| pointee.ty) else {
            return;
        };
        if !self.is_sized(elem) {
            actions.push(Action::Unsupported {
                msg: "Kani's aliasing checks do not support memory intrinsics on unsized types"
                    .to_string(),
            });
            return;
        }
        let count = count.cloned().unwrap_or_else(|| {
            Operand::Constant(ConstOperand {
                span: body.blocks()[0].terminator.source_info.span,
                user_ty: None,
                const_: MirConst::try_from_uint(1, UintTy::Usize).unwrap(),
            })
        });
        if ptr_ty.kind().is_ref() && matches!(ptr, Operand::Constant(_)) {
            // A constant reference points to a constant allocation, which no tag can write.
            return;
        }
        let tag = self.operand_tag(ptr);
        actions.push(Action::AccessCount { ptr: ptr.clone(), tag, count, elem, is_write });
        if is_write {
            // The intrinsic writes memory without shadow memory.
            actions.push(Action::ForgetTags { ptr: ptr.clone() });
        }
    }

    /// A memory intrinsic that copies one value of a sized type from each `src` to its `dst`
    /// (`count` is one or absent) moves the tags of the pointers in it, as copying bytes keeps
    /// their provenance: instead of forgetting the tags of the objects it writes, read the tags
    /// at each `src` before the call and store them at each `dst` after it. A copy by a count that
    /// may not be one, or of values without the pointer paths the checks list, moves the tags of
    /// whole words instead (`copy_word_tags`).
    fn transfer_tags(
        &self,
        body: &mut MutableBody,
        pairs: &[(&Operand, &Operand)],
        count: Option<&Operand>,
        before: &mut Vec<Action>,
        after: &mut Vec<Action>,
    ) {
        let word_copy = |body: &mut MutableBody, before: &mut Vec<Action>| {
            if let (Some(count), [(src, dst)]) = (count, pairs) {
                self.copy_word_tags(body, src, dst, count, before);
            }
        };
        if let Some(count) = count {
            let Operand::Constant(constant) = count else { return word_copy(body, before) };
            if constant.const_.eval_target_usize() != Ok(1) {
                return word_copy(body, before);
            }
        }
        let referent = |operand: &Operand| -> Option<(Place, Ty)> {
            let (Operand::Copy(place) | Operand::Move(place)) = operand else { return None };
            let ty = place.ty(body.locals()).ok()?;
            let pointee = ty.kind().builtin_deref(true)?.ty;
            let mut referent = place.clone();
            referent.projection.push(ProjectionElem::Deref);
            Some((referent, pointee))
        };
        let referents: Vec<_> =
            pairs.iter().map(|(src, dst)| (referent(src), referent(dst), *dst)).collect();
        let mut moves = vec![];
        for referents in referents {
            let (Some((src_place, ty)), Some((dst_place, _)), dst) = referents else {
                return word_copy(body, before);
            };
            if !self.is_sized(ty) {
                return;
            }
            moves.push((src_place, dst_place, ty, dst));
        }
        if count.is_some() && moves.iter().all(|(_, _, ty, _)| self.flat_paths(*ty).is_empty()) {
            return word_copy(body, before);
        }
        // Read every tag before the call, which may overwrite them.
        let mut stores = vec![];
        for (src_place, dst_place, ty, dst) in moves {
            let mut tags = vec![];
            for suffix in self.flat_paths(ty) {
                let tag = match self.path_place_from(&src_place, ty, &suffix) {
                    Some((ptr, _)) => TagValue::Load(ptr),
                    None => TagValue::Const(UNKNOWN_TAG),
                };
                tags.push((suffix, self.read_tag_before(body, tag, before)));
            }
            stores.push((dst_place, ty, tags, dst.clone()));
        }
        for (dst_place, ty, tags, dst) in stores {
            before.retain(|action| !matches!(action, Action::ForgetTags { ptr } if *ptr == dst));
            self.store_tags(&dst_place, ty, tags, after);
        }
    }

    /// A memory intrinsic that copies the `count` values of type `T` at `src` to `dst`, where
    /// `transfer_tags` does not apply. Copying bytes keeps the provenance of the pointers in them,
    /// at any type: instead of forgetting the tags of the object it writes, read the tags of the
    /// words at `src` and store them in the same words at `dst` (`aliasing_write_tags`: the first
    /// `MAX_COPIED_WORDS` words, where both start at a word; it forgets the tags of the other words
    /// it writes). A copy of values that hold no pointer, by a count that is not a constant, keeps
    /// the forgetting, which costs less (byte buffers).
    fn copy_word_tags(
        &self,
        body: &mut MutableBody,
        src: &Operand,
        dst: &Operand,
        count: &Operand,
        before: &mut Vec<Action>,
    ) {
        let pointee = |operand: &Operand| {
            operand.ty(body.locals()).ok().and_then(|ty| ty.kind().builtin_deref(true))
        };
        let (Some(src_pointee), Some(dst_pointee)) = (pointee(src), pointee(dst)) else { return };
        let elem = dst_pointee.ty;
        if src_pointee.ty != elem || !self.is_sized(elem) {
            return;
        }
        // A constant reference points to a constant allocation, which no copy writes.
        let constant_ref = |operand: &Operand| {
            matches!(operand, Operand::Constant(_))
                && operand.ty(body.locals()).is_ok_and(|ty| ty.kind().is_ref())
        };
        if constant_ref(src) || constant_ref(dst) {
            return;
        }
        if !matches!(count, Operand::Constant(_))
            && !self.may_hold_pointer(elem, MAX_RETAG_SEARCH_DEPTH)
        {
            return;
        }
        before.retain(|action| !matches!(action, Action::ForgetTags { ptr } if ptr == dst));
        let span = body.blocks()[0].terminator.source_info.span;
        let tags_local = body.new_local(Ty::unsigned_ty(UintTy::U64), span, Mutability::Mut);
        before.push(Action::ReadTags { ptr: src.clone(), count: count.clone(), elem, tags_local });
        before.push(Action::WriteTags {
            src: src.clone(),
            dst: dst.clone(),
            count: count.clone(),
            elem,
            tags_local,
            from_copy: true,
        });
    }

    /// The default-mode retags of the value of a sized type that the pointer `ptr` points to, in
    /// memory, where its tags are in shadow memory: read each tag, retag, and store the new tags.
    /// A pointer the tracked paths leave out fails as unsupported where Miri retags it, and so does
    /// the whole value if `ptr` is not a place.
    fn retag_pointee_in_memory(
        &self,
        body: &mut MutableBody,
        ptr: &Operand,
        after: &mut Vec<Action>,
    ) {
        let (Operand::Copy(ptr_place) | Operand::Move(ptr_place)) = ptr else { return };
        let Some(ty) = ptr_place
            .ty(body.locals())
            .ok()
            .and_then(|ty| ty.kind().builtin_deref(true))
            .map(|pointee| pointee.ty)
        else {
            return;
        };
        if !self.is_sized(ty) || !self.may_hold_retag(ty, MAX_RETAG_SEARCH_DEPTH) {
            return;
        }
        let mut place = ptr_place.clone();
        place.projection.push(ProjectionElem::Deref);
        let span = body.blocks()[0].terminator.source_info.span;
        let (paths, mut untracked) = self.copy_retag_paths(&place, ty);
        let mut tags = vec![];
        for suffix in paths {
            let Some((ptr, guard)) = self.path_place_from(&place, ty, &suffix) else {
                if self.retag_kind(ty, &suffix).is_some() {
                    untracked.push(vec![]);
                }
                continue;
            };
            let tag = self.read_tag_before(body, TagValue::Load(ptr.clone()), after);
            match self.retag_kind(ty, &suffix) {
                Some(kind) => {
                    let new_tag =
                        body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Mut);
                    after.extend(self.retag(body, &ptr, kind, tag, new_tag, false, guard));
                    tags.push((suffix, TagValue::Local(new_tag)));
                }
                None => tags.push((suffix, tag)),
            }
        }
        self.store_tags(&place, ty, tags, after);
        untracked_copy_retags(untracked, MSG_UNTRACKED_COPY_RETAG, after);
    }

    /// What the terminator of `block` may access, beyond what the instrumentation of this body
    /// lists among its accesses, before it returns: for a call or a drop (whose glue may run a
    /// `Drop` impl), whether or not it is passed pointers, the memory its callee may reach
    /// without its arguments (`callee_reach`). Calls of intrinsics, whose accesses are
    /// instrumented at the call, and of the function that registers a loop contract (it
    /// evaluates the invariant, a specification) reach nothing.
    fn callee_reach(&self, body: &MutableBody, block: &rustc_public::mir::BasicBlock) -> Reach {
        match &block.terminator.kind {
            TerminatorKind::Drop { place, .. } => {
                let ty = place.ty(body.locals()).unwrap();
                // A drop's glue reaches through what it drops: its loads of pointers do not make
                // the root tag a root (`Reach::loads`). A pointer it loads was stored in the
                // iteration, by the loop, whose stores are then write uses (`Reach::runs`), or by
                // a callee, from what it reaches; or before the loop, in an object the loop does
                // not write (the head forgets the tags stored in the others), whose accesses the
                // check where the iteration ends covers.
                let mut reach =
                    callee_reach(self.tcx, Instance::resolve_drop_in_place(ty), !self.pass.watched);
                reach.loads &= reach.all;
                reach
            }
            TerminatorKind::Call { func, .. } => {
                if self.is_loop_contract_register(body, func) {
                    return Reach::default();
                }
                let Some((def, args)) = fn_def(body, func) else { return Reach::everything() };
                if def.as_intrinsic().is_some() {
                    return Reach::default();
                }
                let Ok(instance) = Instance::resolve(def, &args) else {
                    return Reach::everything();
                };
                callee_reach(self.tcx, instance, !self.pass.watched)
            }
            _ => Reach::default(),
        }
    }

    /// The closure of a loop's invariant, from the arguments of the call that registers the
    /// loop's contract (a reference to the closure first), and the stores of the tags of the
    /// pointers it captures by reference at their places: the predicates of
    /// `kani::alias` there read a pointer's tag where the checks store it, and these locals are
    /// not in memory for the checks (`release_spec_addresses`). `None` without such a closure.
    fn invariant_captures(
        &self,
        body: &MutableBody,
        args: &[Operand],
    ) -> Option<(Local, Vec<Action>)> {
        let Some(Operand::Copy(arg) | Operand::Move(arg)) = args.first() else { return None };
        if !arg.projection.is_empty() {
            return None;
        }
        let assignments: Vec<(&Place, &Rvalue)> = body
            .blocks()
            .iter()
            .flat_map(|block| &block.statements)
            .filter_map(|stmt| match &stmt.kind {
                StatementKind::Assign(lhs, rvalue) if lhs.projection.is_empty() => {
                    Some((lhs, rvalue))
                }
                _ => None,
            })
            .collect();
        // The place a reference local points to, through reborrows (`&*r`) and copies: a local,
        // or a field of one (a closure in edition 2021 captures the field place it uses, such as
        // `&s.r`), as the local and the path of the field (`PathElem`).
        let referent = |local: Local| {
            let mut local = local;
            for _ in 0..8 {
                let next = assignments.iter().find_map(|(lhs, rvalue)| {
                    if lhs.local != local {
                        return None;
                    }
                    match rvalue {
                        Rvalue::Ref(_, _, place)
                            if matches!(place.projection.as_slice(), [ProjectionElem::Deref]) =>
                        {
                            Some(Err(place.local))
                        }
                        Rvalue::Ref(_, _, place) => {
                            field_path(&place.projection).map(|path| Ok((place.local, path)))
                        }
                        Rvalue::Use(Operand::Copy(place) | Operand::Move(place), _)
                            if place.projection.is_empty() =>
                        {
                            Some(Err(place.local))
                        }
                        _ => None,
                    }
                })?;
                match next {
                    Ok(target) => return Some(target),
                    Err(through) => local = through,
                }
            }
            None
        };
        let (closure, closure_path) = referent(arg.local)?;
        if !closure_path.is_empty()
            || !matches!(body.locals()[closure].ty.kind(), TyKind::RigidTy(RigidTy::Closure(..)))
        {
            return None;
        }
        let captures: Vec<(Local, Vec<PathElem>)> = assignments
            .iter()
            .filter_map(|(lhs, rvalue)| match rvalue {
                Rvalue::Aggregate(AggregateKind::Closure(..), ops) if lhs.local == closure => {
                    Some(ops)
                }
                _ => None,
            })
            .flatten()
            .filter_map(|op| match op {
                Operand::Copy(place) | Operand::Move(place) if place.projection.is_empty() => {
                    referent(place.local)
                }
                _ => None,
            })
            .collect();
        let mut registers = vec![];
        // The pointers in each captured place: the paths of its local that the place's path
        // starts.
        let mut paths: Vec<(&PathKey, &Local)> = self
            .tags
            .iter()
            .filter(|((local, path), _)| {
                captures
                    .iter()
                    .any(|(captured, prefix)| captured == local && path.starts_with(prefix))
            })
            .collect();
        paths.sort();
        for ((local, path), tag_local) in paths {
            let ty = body.locals()[*local].ty;
            if let Some((place, guard)) = self.path_place(*local, ty, path) {
                // The captured pointer is in memory now: the ungated mode's escape bit.
                if self.pass.footprints_ungated {
                    let meta = place.ty(&self.locals).is_ok_and(|leaf| self.is_dyn_wide(leaf));
                    registers.push(Action::FpEscape {
                        place: place.clone(),
                        guard: guard.clone(),
                        frame: false,
                        meta,
                    });
                }
                registers.push(Action::StoreTag {
                    place,
                    tag: TagValue::Local(*tag_local),
                    guard,
                    outlives_frame: false,
                });
            }
        }
        Some((closure, registers))
    }

    /// Whether a loop of `body` has a `#[kani::loop_modifies]` clause: the binding of its targets
    /// that the macro leaves before the loop (`loop_modifies_binding` in `kani_macros`), which
    /// codegen turns into the targets CBMC havocs.
    fn has_loop_modifies_clause(&self, body: &MutableBody) -> bool {
        body.var_debug_info().iter().any(|info| {
            info.name == "kani_loop_modifies" || info.name == "__kani_empty_loop_clause"
        })
    }

    /// The binding of the `#[kani::loop_modifies]` clause of each loop with a contract whose head
    /// is in `heads`, as the statement that assigns it (block, index), by head. As the loop
    /// contract transformation finds it (`find_loop_modifies_bindings`): the last assignment of a
    /// binding (`loop_modifies_bindings`) on the way up the dominator tree from the loop's head,
    /// which stops at the head of another loop with a contract and at a call that registers one;
    /// the loops take them in reverse postorder, and a binding belongs to one loop only.
    fn loop_modifies_clauses(
        &self,
        body: &MutableBody,
        heads: &[usize],
    ) -> HashMap<usize, (usize, usize)> {
        let mut clauses = HashMap::new();
        if self.modifies_bindings.is_empty() {
            return clauses;
        }
        let (immediate_dominators, rpo_number) =
            crate::kani_middle::transform::loop_contracts::LoopContractPass::immediate_dominators(
                body,
            );
        let mut sorted = heads.to_vec();
        sorted.sort_by_key(|head| rpo_number[*head]);
        let mut found: HashSet<(usize, usize)> = HashSet::new();
        for head in sorted {
            let mut block = Some(head);
            'walk: while let Some(current) = block {
                for (idx, stmt) in body.blocks()[current].statements.iter().enumerate().rev() {
                    if let StatementKind::Assign(place, _) = &stmt.kind
                        && place.projection.is_empty()
                        && self.modifies_bindings.contains(&place.local)
                    {
                        if found.insert((current, idx)) {
                            clauses.insert(head, (current, idx));
                        }
                        break 'walk;
                    }
                }
                if current != head
                    && (heads.contains(&current)
                        || matches!(&body.blocks()[current].terminator.kind,
                            TerminatorKind::Call { func, .. }
                                if self.is_loop_contract_register(body, func)))
                {
                    break;
                }
                block = immediate_dominators[current];
            }
        }
        clauses
    }

    /// The targets of the `#[kani::loop_modifies]` clause whose binding the statement `idx` of
    /// block `bb` assigns: the pointers in its tuple, but those to zero-sized values, which are no
    /// targets (`rvalue_to_assign_targets` in codegen), and none for an empty clause, whose
    /// binding is a reference to a local of zero size. `None` if a target is not a pointer.
    fn loop_modifies_targets(
        &self,
        body: &MutableBody,
        bb: usize,
        idx: usize,
    ) -> Option<Vec<Operand>> {
        let StatementKind::Assign(_, rvalue) = &body.blocks()[bb].statements[idx].kind else {
            return None;
        };
        let operands = match rvalue {
            Rvalue::Aggregate(AggregateKind::Tuple, operands) => operands,
            // An empty clause.
            Rvalue::Ref(_, _, place)
                if place.ty(body.locals()).is_ok_and(|ty| {
                    ty.layout().is_ok_and(|layout| layout.shape().size.bytes() == 0)
                }) =>
            {
                return Some(vec![]);
            }
            _ => return None,
        };
        let mut targets = vec![];
        for operand in operands {
            let ty = operand.ty(body.locals()).ok()?;
            let pointee = match ty.kind().rigid() {
                Some(RigidTy::Ref(_, pointee, _)) | Some(RigidTy::RawPtr(pointee, _)) => *pointee,
                _ => return None,
            };
            let zero_sized = self.is_sized(pointee)
                && pointee.layout().is_ok_and(|layout| layout.shape().size.bytes() == 0);
            if !zero_sized {
                targets.push(operand.clone());
            }
        }
        Some(targets)
    }

    /// Whether `func` is the function that a loop head calls to register the loop's contract, for
    /// a loop whose contract CBMC checks. Without `-Z loop-contracts` the loop contract pass does
    /// not run: CBMC unwinds the loop, and the register function is an ordinary call at the start
    /// of the loop's condition that returns `true` and evaluates nothing. The checks then follow
    /// every iteration as they follow any code, with no head, no check where an iteration ends and
    /// no forgotten tags. Instrumented as a loop with a contract, such a loop would check its
    /// first iteration's end against a snapshot that no entry has recorded yet (the call is not
    /// the loop's latch there), and fail as undecided.
    fn is_loop_contract_register(&self, body: &MutableBody, func: &Operand) -> bool {
        if !self.pass.loop_contracts {
            return false;
        }
        fn_def(body, func).is_some_and(|(def, _)| {
            KaniAttributes::for_def_id(self.tcx, def.def_id()).fn_marker()
                == Some(Symbol::intern("kani_register_loop_contract"))
        })
    }

    /// The memory accesses of a call to a foreign function, which has no MIR to instrument. CBMC
    /// models a few C library functions; their accesses are checked here. Any other foreign
    /// function could access memory in ways the checks cannot see: reaching such a call fails as
    /// unsupported.
    fn foreign_accesses(
        &self,
        instance: Instance,
        args: &[Operand],
        destination: &Place,
        before: &mut Vec<Action>,
        after: &mut Vec<Action>,
    ) {
        let name = instance.name();
        let name = name.rsplit("::").next().unwrap_or(&name).to_string();
        let bytes = Ty::unsigned_ty(UintTy::U8);
        let access = |ptr: &Operand, count: &Operand, is_write: bool, actions: &mut Vec<Action>| {
            actions.push(Action::AccessCount {
                ptr: ptr.clone(),
                tag: self.operand_tag(ptr),
                count: count.clone(),
                elem: bytes,
                is_write,
            });
            if is_write {
                actions.push(Action::ForgetTags { ptr: ptr.clone() });
            }
        };
        match (name.as_str(), args) {
            ("memset", [dst, _, count]) => access(dst, count, true, before),
            ("memcpy" | "memmove", [dst, src, count]) => {
                access(src, count, false, before);
                access(dst, count, true, before);
                self.escape_idata(src, before);
            }
            ("memcmp" | "bcmp", [a, b, count]) => {
                access(a, count, false, before);
                access(b, count, false, before);
            }
            ("strlen", [s]) => after.push(Action::AccessStrlen {
                ptr: s.clone(),
                tag: self.operand_tag(s),
                count: destination.clone(),
            }),
            _ => before.push(Action::Unsupported {
                msg: format!(
                    "Kani's aliasing checks cannot check the memory accesses of the foreign \
                     function `{name}`"
                ),
            }),
        }
    }

    /// The read-only check of a call to `atomic_load` that needs writable memory. Miri's rule for
    /// atomics on read-only memory (`atomic_access_check` in its `data_race.rs`, and the standard
    /// library's "Atomic accesses to read-only memory"): every store and read-modify-write, a
    /// compare-exchange that fails included, needs writable memory, and so does a load whose
    /// ordering is not `Relaxed` or that is wider than a pointer; fences access no memory. The
    /// others are writes (`intrinsic_accesses`), which the read-only check of writes covers; such a
    /// load reads, so it gets a check of its own, and its access stays a read. An ordering the
    /// checks cannot read counts as not `Relaxed`.
    fn atomic_load_writable(
        &self,
        body: &MutableBody,
        func: &Operand,
        args: &[Operand],
        actions: &mut Vec<Action>,
    ) {
        let Some((def, generic_args)) = fn_def(body, func) else { return };
        let Some(intrinsic) = def.as_intrinsic() else { return };
        if !intrinsic.fn_name().starts_with("atomic_load") {
            return;
        }
        // `atomic_load::<T, ORD, VOLATILE>`: `ORD` is an `AtomicOrdering`, `Relaxed` being 0.
        let Some(GenericArgKind::Type(elem)) = generic_args.0.first() else { return };
        let relaxed = match generic_args.0.get(1) {
            Some(GenericArgKind::Const(ordering)) => match ordering.kind() {
                TyConstKind::Value(_, value) => {
                    value.read_uint().is_ok_and(|ordering| ordering == 0)
                }
                _ => false,
            },
            _ => false,
        };
        let pointer = MachineInfo::target_pointer_width().bytes() as u64;
        let narrow =
            elem.layout().is_ok_and(|layout| layout.shape().size.bytes() as u64 <= pointer);
        if relaxed && narrow {
            return;
        }
        if let Some(ptr) = args.first() {
            actions.push(Action::AtomicLoadWritable { ptr: ptr.clone(), elem: *elem });
        }
    }

    /// The memory accesses of a call to the intrinsic `name`.
    fn intrinsic_accesses(
        &self,
        body: &MutableBody,
        name: &str,
        args: &[Operand],
        actions: &mut Vec<Action>,
    ) {
        match name {
            "copy" | "copy_nonoverlapping" => {
                self.access_count(body, &args[0], Some(&args[2]), false, actions);
                self.access_count(body, &args[1], Some(&args[2]), true, actions);
                self.escape_idata(&args[0], actions);
            }
            "volatile_copy_memory" | "volatile_copy_nonoverlapping_memory" => {
                self.access_count(body, &args[1], Some(&args[2]), false, actions);
                self.access_count(body, &args[0], Some(&args[2]), true, actions);
                self.escape_idata(&args[1], actions);
            }
            "write_bytes" | "volatile_set_memory" => {
                self.access_count(body, &args[0], Some(&args[2]), true, actions);
            }
            "compare_bytes" => {
                self.access_count(body, &args[0], Some(&args[2]), false, actions);
                self.access_count(body, &args[1], Some(&args[2]), false, actions);
            }
            "raw_eq" => {
                self.access_count(body, &args[0], None, false, actions);
                self.access_count(body, &args[1], None, false, actions);
            }
            // A swap reads and writes both sides; the write is the stronger check.
            "typed_swap_nonoverlapping" => {
                self.access_count(body, &args[0], None, true, actions);
                self.access_count(body, &args[1], None, true, actions);
                self.escape_idata(&args[0], actions);
                self.escape_idata(&args[1], actions);
            }
            "volatile_load" | "unaligned_volatile_load" => {
                self.access_count(body, &args[0], None, false, actions);
                self.escape_idata(&args[0], actions);
            }
            "volatile_store" | "unaligned_volatile_store" | "nontemporal_store" => {
                self.access_count(body, &args[0], None, true, actions);
            }
            "simd_gather" | "simd_scatter" | "simd_masked_load" | "simd_masked_store" => {
                actions.push(Action::Unsupported {
                    msg: format!("Kani's aliasing checks do not support the `{name}` intrinsic"),
                });
            }
            _ if name.starts_with("atomic_") && !name.contains("fence") => {
                let is_write = !name.starts_with("atomic_load");
                self.access_count(body, &args[0], None, is_write, actions);
            }
            _ => {}
        }
        // The ungated mode's escape bit: the value that a storing intrinsic writes to memory
        // (`escape_operand`). Other atomics write values computed from the old one.
        let value = if name.starts_with("atomic_store") || name.starts_with("atomic_xchg") {
            args.get(1)
        } else if name.starts_with("atomic_cxchg") {
            args.get(2)
        } else if matches!(
            name,
            "volatile_store" | "unaligned_volatile_store" | "nontemporal_store"
        ) {
            args.get(1)
        } else {
            None
        };
        if let Some(value) = value {
            self.escape_operand(body, value, actions);
        }
    }

    /// A tag that does not depend on memory written later: a tag loaded from shadow memory is
    /// read into a new local by `actions`.
    fn read_tag_before(
        &self,
        body: &mut MutableBody,
        tag: TagValue,
        actions: &mut Vec<Action>,
    ) -> TagValue {
        if !matches!(tag, TagValue::Load(_)) {
            return tag;
        }
        let span = body.blocks()[0].terminator.source_info.span;
        let tag_local = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Mut);
        actions.push(Action::SetTag { tag_local, value: tag });
        TagValue::Local(tag_local)
    }

    /// The instrumentation after a write of a value of type `ty` to `place` in memory: forget the
    /// tags in its bytes, then store the tags of the pointers it holds (`tags`, by path). In the
    /// ungated mode, the escape bit sees every pointer the value holds, whatever its tag
    /// (`escape_actions`).
    fn store_tags(
        &self,
        place: &Place,
        ty: Ty,
        tags: Vec<(Vec<PathElem>, TagValue)>,
        after: &mut Vec<Action>,
    ) {
        self.store_tags_seen(place, ty, tags, false, after)
    }

    /// Whether a value of type `ty` that reaches memory, with the tags `tags` its paths list, needs
    /// `store_tags`: where it has tags to store, and in the ungated mode for every sized value, whose
    /// pointers the escape bit must see whether or not the paths list them (function pointers,
    /// pointers past the paths' bounds, coroutines, unions). The one rule of the stores that run only
    /// where they have something to store: an argument whose address is taken, at the function's
    /// entry, and a local whose drop glue gets its address. Every other store runs `store_tags`
    /// unconditionally.
    fn stores_value(&self, ty: Ty, tags: &[(Vec<PathElem>, TagValue)]) -> bool {
        !tags.is_empty() || (self.pass.footprints_ungated && self.is_sized(ty))
    }

    /// `store_tags`, where `seen` says that the escape bit already saw every pointer of the value
    /// (`escape_seen`): then the store needs no escape of its own.
    fn store_tags_seen(
        &self,
        place: &Place,
        ty: Ty,
        tags: Vec<(Vec<PathElem>, TagValue)>,
        seen: bool,
        after: &mut Vec<Action>,
    ) {
        after.push(Action::ClearTags { place: place.clone() });
        let frame = !place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref));
        if !seen {
            self.escape_actions(place, ty, frame, after);
        }
        for (suffix, tag) in tags {
            if matches!(tag, TagValue::Const(UNKNOWN_TAG)) {
                continue;
            }
            if let Some((ptr, guard)) = self.path_place_from(place, ty, &suffix) {
                // A local of this function dies with it, and so may the tags stored in it.
                let outlives_frame =
                    ptr.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref));
                after.push(Action::StoreTag { place: ptr, tag, guard, outlives_frame });
            }
        }
    }

    /// The ungated mode's escape bit (`Action::FpEscape`) for the value of type `ty` at `place`,
    /// just stored in memory or about to be converted into a union value: each pointer it holds,
    /// by its paths, and the bit itself where the paths cannot list them all
    /// (`escape_paths_complete`), a union's bytes among them. Nothing outside the ungated mode,
    /// where the gate never passes.
    /// `frame`: the value is stored in a local of this function (`Action::FpEscape`); a value
    /// converted into a union is not (its later stores are not seen).
    fn escape_actions(&self, place: &Place, ty: Ty, frame: bool, out: &mut Vec<Action>) {
        if !self.pass.footprints_ungated {
            return;
        }
        for suffix in self.prov_paths(ty) {
            if let Some((ptr, guard)) = self.path_place_from(place, ty, &suffix) {
                let meta = ptr.ty(&self.locals).is_ok_and(|leaf| self.is_dyn_wide(leaf));
                out.push(Action::FpEscape { place: ptr, guard, frame, meta });
            } else {
                out.push(Action::FpEscapeUnknown { frame });
            }
        }
        if !self.escape_paths_complete(ty) {
            out.push(Action::FpEscapeUnknown { frame });
        }
        // The integers of a pointer's size or more: their bits can name an object (an address a
        // program computed from a pointer), and a later read of the bytes as a pointer uses
        // them, so the bit reads each such word as a pointer (and the second word of a
        // 16-byte one).
        let (words, complete) = self.int_word_paths(ty);
        for suffix in words {
            if let Some((word, guard)) = self.path_place_from(place, ty, &suffix) {
                let meta = word.ty(&self.locals).is_ok_and(|leaf| {
                    leaf.layout().is_ok_and(|layout| layout.shape().size.bytes() > 8)
                });
                out.push(Action::FpEscape { place: word, guard, frame, meta });
            } else {
                out.push(Action::FpEscapeUnknown { frame });
            }
        }
        if !complete {
            out.push(Action::FpEscapeUnknown { frame });
        }
    }

    /// The paths to the integers of a pointer's size or more inside a value of type `ty`
    /// (`is_int_word`), within the bounds of the paths, and whether they are all of them: a
    /// value whose integers the walk cannot list (past its depth or path bounds, in a kind it
    /// does not enter) counts as incomplete. A union's bytes are unknown to the escape bit
    /// already (`escape_paths_complete`).
    fn int_word_paths(&self, ty: Ty) -> (Vec<Vec<PathElem>>, bool) {
        let mut out = vec![];
        let complete = self.int_word_walk(ty, vec![], MAX_PATH_DEPTH, &mut out);
        (out, complete)
    }

    fn int_word_walk(
        &self,
        ty: Ty,
        prefix: Vec<PathElem>,
        depth: usize,
        out: &mut Vec<Vec<PathElem>>,
    ) -> bool {
        if is_int_word(ty) {
            if out.len() >= MAX_PATHS_PER_LOCAL {
                return false;
            }
            out.push(prefix);
            return true;
        }
        use rustc_middle::ty::TyKind as K;
        let internal = rustc_internal::internal(self.tcx, ty);
        let typing_env = TypingEnv::fully_monomorphized();
        let normalize = |field_ty: Unnormalized<'tcx, rustc_middle::ty::Ty<'tcx>>| {
            rustc_internal::stable(self.tcx.normalize_erasing_regions(typing_env, field_ty))
        };
        let mut fields: Vec<(Vec<PathElem>, Ty)> = vec![];
        match internal.kind() {
            K::Tuple(tys) => {
                for (index, field_ty) in tys.iter().enumerate() {
                    fields.push((
                        vec![PathElem::Field(index)],
                        normalize(Unnormalized::new(field_ty)),
                    ));
                }
            }
            K::Adt(def, args) if !def.is_union() => {
                for (variant_index, variant) in def.variants().iter_enumerated() {
                    for (field_index, field) in variant.fields.iter_enumerated() {
                        let mut elems = vec![];
                        if def.is_enum() {
                            elems.push(PathElem::Downcast(variant_index.as_usize()));
                        }
                        elems.push(PathElem::Field(field_index.as_usize()));
                        fields.push((elems, normalize(field.ty(self.tcx, args))));
                    }
                }
            }
            K::Closure(_, args) => {
                for (index, field_ty) in args.as_closure().upvar_tys().iter().enumerate() {
                    fields.push((
                        vec![PathElem::Field(index)],
                        normalize(Unnormalized::new(field_ty)),
                    ));
                }
            }
            K::Pat(inner, _) => {
                fields.push((vec![PathElem::Field(0)], normalize(Unnormalized::new(inner))))
            }
            K::Array(elem, len) => {
                let elem = normalize(Unnormalized::new(elem));
                let Some(len) = len.try_to_target_usize(self.tcx) else { return false };
                if len > MAX_PATHS_PER_LOCAL as u64 {
                    return !self.may_hold_int_word(elem);
                }
                for index in 0..len {
                    fields.push((vec![PathElem::Index(index as usize)], elem));
                }
            }
            // No integer word, or one the escape bit sees otherwise: scalars (the words took
            // theirs above), pointers (`prov_paths`), unions (unknown), and the kinds a sized
            // monomorphic value does not have.
            K::RawPtr(..)
            | K::Ref(..)
            | K::FnPtr(..)
            | K::Bool
            | K::Char
            | K::Int(_)
            | K::Uint(_)
            | K::Float(_)
            | K::Never
            | K::FnDef(..)
            | K::Adt(..) => return true,
            // Values the walk does not enter.
            K::Str
            | K::Foreign(_)
            | K::Slice(_)
            | K::Dynamic(..)
            | K::CoroutineClosure(..)
            | K::Coroutine(..)
            | K::CoroutineWitness(..)
            | K::UnsafeBinder(_)
            | K::View(..)
            | K::Alias(..)
            | K::Param(_)
            | K::Bound(..)
            | K::Placeholder(_)
            | K::Infer(_)
            | K::Error(_) => return false,
        }
        if fields.is_empty() {
            return true;
        }
        if depth == 0 {
            return fields.iter().all(|(_, field_ty)| !self.may_hold_int_word(*field_ty));
        }
        let mut complete = true;
        for (elems, field_ty) in fields {
            let mut path = prefix.clone();
            path.extend(elems);
            complete &= self.int_word_walk(field_ty, path, depth - 1, out);
        }
        complete
    }

    /// Whether a value of type `ty` may hold an integer of a pointer's size or more, at any depth
    /// (`int_word_walk`'s answer past its bounds): yes for every kind it does not list.
    fn may_hold_int_word(&self, ty: Ty) -> bool {
        let mut out = vec![];
        !self.int_word_walk(ty, vec![], MAX_PATH_DEPTH, &mut out) || !out.is_empty()
    }

    /// Whether the pointer type `ty` is wide with a vtable for metadata: a pointer to `dyn
    /// Trait`, or to a struct whose last field is one.
    fn is_dyn_wide(&self, ty: Ty) -> bool {
        let Some(pointee) = ty.kind().builtin_deref(true).map(|deref| deref.ty) else {
            return false;
        };
        let internal = rustc_internal::internal(self.tcx, pointee);
        let tail = self.tcx.struct_tail_for_codegen(internal, TypingEnv::fully_monomorphized());
        matches!(tail.kind(), rustc_middle::ty::TyKind::Dynamic(..))
    }

    /// The escape bit after a read-modify-write of the atomic at `ptr` (`is_atomic_rmw`): the
    /// value it left may name any object. A pointer's (`AtomicPtr`'s `fetch_or`, `fetch_xor`,
    /// `fetch_byte_add`, ...) counts as an unknown store; an integer word is read as a pointer,
    /// as a store of it is (`escape_actions`); a narrower integer names no object.
    fn escape_rmw(&self, body: &MutableBody, ptr: &Operand, out: &mut Vec<Action>) {
        if !self.pass.footprints_ungated {
            return;
        }
        let pointee = ptr
            .ty(body.locals())
            .ok()
            .and_then(|ty| ty.kind().builtin_deref(true).map(|deref| deref.ty));
        let place = match ptr {
            Operand::Copy(place) | Operand::Move(place) => {
                let mut place = place.clone();
                place.projection.push(ProjectionElem::Deref);
                Some(place)
            }
            _ => None,
        };
        match (pointee, place) {
            (Some(pointee), Some(place)) if !is_prov_leaf(pointee) => {
                self.escape_actions(&place, pointee, false, out)
            }
            _ => out.push(Action::FpEscapeUnknown { frame: false }),
        }
    }

    /// The escape bit for the value of `operand`, before it is converted into a union value or
    /// stored by an intrinsic: the pointers of a place's value (`escape_actions`). A constant's
    /// pointers are into globals, which the gate's check of globals covers.
    fn escape_operand(&self, body: &MutableBody, operand: &Operand, out: &mut Vec<Action>) {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => match place.ty(body.locals()) {
                Ok(ty) => self.escape_actions(place, ty, false, out),
                Err(_) => out.push(Action::FpEscapeUnknown { frame: false }),
            },
            // A constant's pointers are into globals, which the check of globals covers only
            // where a pointer of the call points into them: the bit is set where the constant
            // may hold a pointer (`const_may_carry`), whatever the tracked object.
            Operand::Constant(constant) => {
                if self.pass.footprints_ungated && self.const_may_carry(constant) {
                    out.push(Action::FpEscapeUnknown { frame: false });
                }
            }
            // A `bool`.
            Operand::RuntimeChecks(_) => {}
        }
    }

    /// Whether the value of `constant` may hold a pointer's provenance: its type may carry one
    /// (`may_carry_provenance`), and its allocation holds a pointer, or it is not evaluated yet.
    fn const_may_carry(&self, constant: &ConstOperand) -> bool {
        self.may_carry_provenance(constant.const_.ty(), MAX_RETAG_SEARCH_DEPTH)
            && match constant.const_.kind() {
                ConstantKind::Allocated(alloc) => !alloc.provenance.ptrs.is_empty(),
                ConstantKind::ZeroSized => false,
                ConstantKind::Ty(_) | ConstantKind::Unevaluated(_) | ConstantKind::Param(_) => true,
            }
    }

    /// The ungated mode's escape bit where pointers are converted into a union value, whose later
    /// stores the pointer paths cannot list (`escape_actions`): the operands of a union's
    /// aggregate, and the value that a transmute converts into a type whose paths are incomplete,
    /// before the assignment; the value written into a union's field, after it.
    fn union_escapes(
        &self,
        body: &MutableBody,
        lhs: &Place,
        lhs_ty: Ty,
        rvalue: &Rvalue,
        before: &mut Vec<Action>,
        after: &mut Vec<Action>,
    ) {
        if !self.pass.footprints_ungated {
            return;
        }
        match rvalue {
            Rvalue::Aggregate(AggregateKind::Adt(def, ..), operands)
                if def.kind() == AdtKind::Union =>
            {
                for operand in operands {
                    self.escape_operand(body, operand, before);
                }
            }
            Rvalue::Cast(CastKind::Transmute | CastKind::BoxDerefTransmute, operand, target)
                if !self.prov_complete(*target, false) =>
            {
                self.escape_operand(body, operand, before);
            }
            // No conversion into a union value, or one into a type whose values the paths list:
            // the stores of the value see its pointers (`store_tags`), and the reads of a
            // constant that may hold a union see its provenance (`read_operand`).
            Rvalue::Aggregate(..)
            | Rvalue::Cast(..)
            | Rvalue::AddressOf(..)
            | Rvalue::BinaryOp(..)
            | Rvalue::CheckedBinaryOp(..)
            | Rvalue::CopyForDeref(..)
            | Rvalue::Discriminant(..)
            | Rvalue::Len(..)
            | Rvalue::Ref(..)
            | Rvalue::Repeat(..)
            | Rvalue::ThreadLocalRef(..)
            | Rvalue::UnaryOp(..)
            | Rvalue::Use(..)
            | Rvalue::Reborrow(..) => {}
        }
        if through_union_field(body, lhs) {
            self.escape_actions(lhs, lhs_ty, false, after);
        }
    }

    /// Whether the escape bit saw every pointer of the value that an assignment of `rvalue` stores,
    /// before the store: a union's aggregate, whose one operand `union_escapes` escapes before the
    /// assignment (the union's other bytes are uninitialized), and a constant, or a repeat of one,
    /// whose allocation holds no pointer (`const_may_carry`). Every other value is escaped where
    /// it is stored (`escape_actions`), and a union's bytes count as unknown there.
    fn escape_seen(&self, rvalue: &Rvalue) -> bool {
        match rvalue {
            Rvalue::Aggregate(AggregateKind::Adt(def, ..), _) => def.kind() == AdtKind::Union,
            Rvalue::Use(Operand::Constant(constant), _)
            | Rvalue::Repeat(Operand::Constant(constant), _) => !self.const_may_carry(constant),
            Rvalue::Aggregate(..)
            | Rvalue::Cast(..)
            | Rvalue::AddressOf(..)
            | Rvalue::BinaryOp(..)
            | Rvalue::CheckedBinaryOp(..)
            | Rvalue::CopyForDeref(..)
            | Rvalue::Discriminant(..)
            | Rvalue::Len(..)
            | Rvalue::Ref(..)
            | Rvalue::Repeat(..)
            | Rvalue::ThreadLocalRef(..)
            | Rvalue::UnaryOp(..)
            | Rvalue::Use(..)
            | Rvalue::Reborrow(..) => false,
        }
    }

    /// Whether the paths of `ty` list every value inside it that may carry a pointer's provenance
    /// (`prov_complete`): not if it holds a union with bytes (a `MaybeUninit` among them), whose
    /// bytes may hold any pointer whatever the conversions into it, nor anything a walk cannot
    /// follow (a kind of type it does not enter, past its depth or path bounds).
    fn escape_paths_complete(&self, ty: Ty) -> bool {
        self.prov_complete(ty, false)
    }

    /// The instrumentation before and after a statement.
    fn statement_actions(
        &self,
        body: &mut MutableBody,
        kind: &StatementKind,
    ) -> (Vec<Action>, Vec<Action>) {
        let mut actions = vec![];
        let mut after = vec![];
        let spec_local = match kind {
            StatementKind::Assign(place, _) => Some(place.local),
            StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => Some(*local),
            _ => None,
        };
        if spec_local.is_some_and(|local| self.spec_locals.contains(&local)) {
            return (actions, after);
        }
        match kind {
            StatementKind::Assign(lhs, rvalue) => {
                let lhs_ty = lhs.ty(body.locals()).unwrap();
                // A write to memory stores the tags of the pointers it writes in shadow memory.
                let stores_tags = self.is_memory(lhs) && self.is_sized(lhs_ty);
                let span = body.blocks()[0].terminator.source_info.span;
                let dest = if stores_tags && is_pointer(lhs_ty) {
                    Some(body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Mut))
                } else {
                    self.dest_tag(lhs)
                };
                let mut new_tag = None;
                // Whether the rvalue's instrumentation already wrote `lhs`.
                let mut lhs_written = false;
                // Miri evaluates the destination before the rvalue (`eval_rvalue_into_place`).
                self.eval_place(body, lhs, &mut actions);
                match rvalue {
                    Rvalue::Ref(_, borrow_kind, place) => {
                        self.eval_place(body, place, &mut actions);
                        let parent =
                            self.place_tag(body, place).unwrap_or(TagValue::Const(UNKNOWN_TAG));
                        let is_shared = matches!(borrow_kind, BorrowKind::Shared);
                        let ty = place.ty(body.locals()).unwrap();
                        if self.ref_copies_parent_tag(borrow_kind, ty) {
                            // No new tag. `run` keeps the parent's tag alive for this copy.
                            new_tag = Some(parent);
                        } else if lhs.projection.is_empty()
                            && self.pass_through.contains_key(&lhs.local)
                        {
                            // The callee's entry retag reads the same bytes through the same
                            // parent and creates the reference's tag (`pass_through_reborrows`).
                            new_tag = Some(parent);
                        } else {
                            actions.extend(self.reborrow(
                                body,
                                place,
                                parent,
                                dest,
                                is_shared,
                                false,
                                true,
                                vec![],
                            ));
                        }
                    }
                    Rvalue::AddressOf(_, place) => {
                        self.eval_place(body, place, &mut actions);
                        new_tag = Some(
                            self.place_tag(body, place).unwrap_or(TagValue::Const(UNKNOWN_TAG)),
                        );
                    }
                    Rvalue::Use(operand, _) => {
                        self.read_operand(body, operand, &mut actions);
                        new_tag = Some(self.operand_tag(operand));
                    }
                    Rvalue::Cast(cast_kind, operand, _) => {
                        self.read_operand(body, operand, &mut actions);
                        let keeps_provenance = matches!(
                            cast_kind,
                            CastKind::PtrToPtr
                                | CastKind::Subtype
                                | CastKind::Transmute
                                | CastKind::PointerCoercion(
                                    PointerCoercion::MutToConstPointer
                                        | PointerCoercion::ArrayToPointer
                                        | PointerCoercion::Unsize
                                )
                        );
                        // Exposure is per allocation: the library records it only if the
                        // pointer belongs to the tracked object, so it needs the pointer. A
                        // function pointer exposes no data allocation, and Miri records nothing
                        // for it (`tb_expose_tag`).
                        if matches!(cast_kind, CastKind::PointerExposeAddress)
                            && operand.ty(body.locals()).unwrap().kind().is_raw_ptr()
                        {
                            let ptr = match operand {
                                Operand::Move(place) => Operand::Copy(place.clone()),
                                _ => operand.clone(),
                            };
                            actions.push(Action::Expose { tag: self.operand_tag(operand), ptr });
                        }
                        new_tag = Some(match cast_kind {
                            // The pointer inside a `Box`.
                            CastKind::BoxDerefTransmute => self.operand_tag(operand),
                            // Any exposed tag.
                            CastKind::PointerWithExposedProvenance => {
                                actions.push(Action::NoteExposed);
                                TagValue::Const(EXPOSED_TAG)
                            }
                            _ if keeps_provenance => self.operand_tag(operand),
                            _ => TagValue::Const(UNKNOWN_TAG),
                        });
                    }
                    Rvalue::Reborrow(_, _, place) => {
                        // A bitwise copy of `place`, like a `Use` of it.
                        self.eval_place(body, place, &mut actions);
                        self.read(body, place, &mut actions);
                        new_tag = Some(self.operand_tag(&Operand::Copy(place.clone())));
                    }
                    Rvalue::CopyForDeref(place) => {
                        self.eval_place(body, place, &mut actions);
                        self.read(body, place, &mut actions);
                        new_tag = Some(self.operand_tag(&Operand::Copy(place.clone())));
                    }
                    Rvalue::Discriminant(place) => {
                        // Reading the discriminant reads the tag, not the whole value.
                        self.eval_place(body, place, &mut actions);
                        let ty = place.ty(body.locals()).unwrap();
                        if let Some(tag) = self.place_tag(body, place)
                            && let Some((offset, size, _)) = enum_tag_bytes(ty)
                        {
                            actions.push(Action::AccessBytes {
                                place: place.clone(),
                                offset,
                                size,
                                tag,
                                is_write: false,
                            });
                        }
                    }
                    Rvalue::BinaryOp(bin_op, lhs_op, rhs_op)
                    | Rvalue::CheckedBinaryOp(bin_op, lhs_op, rhs_op) => {
                        self.read_operand(body, lhs_op, &mut actions);
                        self.read_operand(body, rhs_op, &mut actions);
                        if *bin_op == BinOp::Offset {
                            new_tag = Some(self.operand_tag(lhs_op));
                        }
                    }
                    Rvalue::UnaryOp(_, operand) | Rvalue::Repeat(operand, _) => {
                        self.read_operand(body, operand, &mut actions);
                    }
                    Rvalue::Aggregate(kind, operands) => {
                        if let Some(tag) = self.place_tag(body, lhs)
                            && !matches!(kind, AggregateKind::RawPtr(..))
                            && operands.iter().any(|operand| self.may_read_from(body, operand, lhs))
                        {
                            self.aggregate_in_place(
                                body,
                                lhs,
                                lhs_ty,
                                tag,
                                kind,
                                operands,
                                &mut actions,
                            );
                            lhs_written = true;
                        } else {
                            for operand in operands {
                                self.read_operand(body, operand, &mut actions);
                            }
                        }
                        // A raw pointer built from a data pointer and metadata
                        // (`ptr::from_raw_parts`) has the data pointer's provenance.
                        if matches!(kind, AggregateKind::RawPtr(..)) {
                            new_tag = Some(self.operand_tag(&operands[0]));
                        }
                    }
                    // The length of a slice is in the pointer to it.
                    Rvalue::Len(place) => self.eval_place(body, place, &mut actions),
                    Rvalue::ThreadLocalRef(_) => {}
                }
                if !lhs_written {
                    self.write(body, lhs, &mut actions);
                }
                if let Some(tag_local) = dest
                    && !actions.iter().any(|a| matches!(a, Action::NewBorrow { .. }))
                {
                    let value = new_tag.unwrap_or(TagValue::Const(UNKNOWN_TAG));
                    actions.push(Action::SetTag { tag_local, value });
                }
                // The pointers inside an aggregate value.
                let assignments: Vec<_> = self
                    .inner_tags(lhs)
                    .into_iter()
                    .map(|(suffix, tag_local)| {
                        let ty = lhs.ty(body.locals()).unwrap();
                        (tag_local, self.rvalue_subtag(rvalue, ty, &suffix))
                    })
                    .collect();
                if !assignments.is_empty() {
                    actions.push(Action::SetTags { assignments });
                }
                // Miri retags the references and `Box`es of a value that a typed copy writes under
                // the default retag mode, once the value is in its place (`default_mode_retags`):
                // a copy with a retag, an aggregate, a repeat, a transmute, an unsizing cast and a
                // reborrow rvalue. Here those of a destination whose pointers have tag locals; one
                // in memory is retagged with the tags it stores, below. A pointer whose local's
                // bounds give it no tag local, and one the bounds of the destination's type leave
                // out, cannot be retagged: the statement fails as unsupported where Miri retags
                // it. The binding of a loop modifies clause holds no value to retag
                // (`loop_modifies_bindings`), nor do the temporaries that carry its targets into
                // it (`loop_modifies_temps`).
                // Nor are the copies of the contract machinery of a function with a footprint,
                // which move the function's arguments and result between its closures and helpers
                // (`FpContext::machinery`).
                let retags = default_mode_retags(rvalue)
                    && !self.fp.machinery
                    && !(lhs.projection.is_empty()
                        && (self.modifies_bindings.contains(&lhs.local)
                            || self.modifies_temps.contains(&lhs.local)));
                let untracked_msg = if matches!(rvalue, Rvalue::Use(..)) {
                    MSG_UNTRACKED_COPY_RETAG
                } else {
                    MSG_UNTRACKED_VALUE_RETAG
                };
                let source_view =
                    if retags { self.source_view_retag(body, rvalue, lhs_ty) } else { None };
                if let Some(SourceView::ReadSource { paths }) = &source_view {
                    after.extend(self.source_reads(body, rvalue, paths));
                }
                let unsize = if retags { self.unsize_source(body, rvalue, lhs_ty) } else { None };
                if retags
                    && !self.is_memory(lhs)
                    && let Some((local, prefix)) = path_key(lhs)
                {
                    let (paths, mut untracked) = self.copy_retag_paths(lhs, lhs_ty);
                    if matches!(source_view, Some(SourceView::Unmodeled)) {
                        after
                            .push(Action::Unsupported { msg: MSG_UNMODELED_TRANSMUTE.to_string() });
                    }
                    for suffix in paths {
                        let sites =
                            self.default_retag_sites(lhs_ty, &suffix, &source_view, &unsize);
                        if sites.is_empty() {
                            continue;
                        }
                        let mut full = prefix.clone();
                        full.extend_from_slice(&suffix);
                        let tag_local = self.tags.get(&(local, full)).copied();
                        let owned = self.retag_parent_owned(rvalue, &suffix);
                        match (tag_local, self.path_place_from(lhs, lhs_ty, &suffix)) {
                            (Some(tag_local), Some((ptr, guard))) => {
                                for site in sites {
                                    let ptr = self.retag_pointer(body, &ptr, site, &mut after);
                                    let actions = if owned {
                                        self.retag_read(
                                            body,
                                            &ptr,
                                            site.kind,
                                            TagValue::Local(tag_local),
                                            guard.clone(),
                                        )
                                    } else {
                                        self.retag(
                                            body,
                                            &ptr,
                                            site.kind,
                                            TagValue::Local(tag_local),
                                            tag_local,
                                            false,
                                            guard.clone(),
                                        )
                                    };
                                    after.extend(actions);
                                }
                            }
                            (None, Some((_, guard))) => untracked.push(guard),
                            (_, None) => untracked.push(vec![]),
                        }
                    }
                    untracked_copy_retags(untracked, untracked_msg, &mut after);
                }
                if stores_tags {
                    // The default-mode retags of a value written to memory (see above): the new
                    // tag is the one stored. The pointers the stored paths leave out have no tag,
                    // and their retags fail as unsupported.
                    let (paths, mut untracked) = if retags {
                        self.copy_retag_paths(lhs, lhs_ty)
                    } else {
                        (self.flat_paths(lhs_ty), vec![])
                    };
                    if matches!(source_view, Some(SourceView::Unmodeled)) {
                        after
                            .push(Action::Unsupported { msg: MSG_UNMODELED_TRANSMUTE.to_string() });
                    }
                    // The tags are read before the write, which may overwrite where they are.
                    let mut tags = vec![];
                    for suffix in paths {
                        let tag = if suffix.is_empty() {
                            TagValue::Local(dest.unwrap())
                        } else {
                            self.rvalue_subtag(rvalue, lhs_ty, &suffix)
                        };
                        let mut tag = self.read_tag_before(body, tag, &mut actions);
                        let sites = if retags {
                            self.default_retag_sites(lhs_ty, &suffix, &source_view, &unsize)
                        } else {
                            vec![]
                        };
                        let owned = self.retag_parent_owned(rvalue, &suffix);
                        if !sites.is_empty() {
                            match self.path_place_from(lhs, lhs_ty, &suffix) {
                                Some((ptr, guard)) => {
                                    for site in sites {
                                        let ptr = self.retag_pointer(body, &ptr, site, &mut after);
                                        if owned {
                                            after.extend(self.retag_read(
                                                body,
                                                &ptr,
                                                site.kind,
                                                tag.clone(),
                                                guard.clone(),
                                            ));
                                            continue;
                                        }
                                        let new_tag = body.new_local(
                                            Ty::unsigned_ty(UintTy::U8),
                                            span,
                                            Mutability::Mut,
                                        );
                                        after.extend(self.retag(
                                            body,
                                            &ptr,
                                            site.kind,
                                            tag,
                                            new_tag,
                                            false,
                                            guard.clone(),
                                        ));
                                        tag = TagValue::Local(new_tag);
                                    }
                                }
                                None => untracked.push(vec![]),
                            }
                        }
                        tags.push((suffix, tag));
                    }
                    let seen = self.escape_seen(rvalue);
                    self.store_tags_seen(lhs, lhs_ty, tags, seen, &mut after);
                    untracked_copy_retags(untracked, untracked_msg, &mut after);
                }
                self.union_escapes(body, lhs, lhs_ty, rvalue, &mut actions, &mut after);
            }
            StatementKind::SetDiscriminant { place, variant_index } => {
                // Setting the discriminant writes the tag, unless the variant is the one a niche
                // does not encode.
                self.eval_place(body, place, &mut actions);
                let ty = place.ty(body.locals()).unwrap();
                if let Some(tag) = self.place_tag(body, place)
                    && let Some((offset, size, untagged)) = enum_tag_bytes(ty)
                    && untagged != Some(*variant_index)
                {
                    actions.push(Action::AccessBytes {
                        place: place.clone(),
                        offset,
                        size,
                        tag,
                        is_write: true,
                    });
                }
            }
            StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(copy)) => {
                // Miri evaluates the operands (`eval_nondiverging_intrinsic`) before copying.
                for operand in [&copy.src, &copy.dst, &copy.count] {
                    self.read_operand(body, operand, &mut actions);
                }
                self.access_count(body, &copy.src, Some(&copy.count), false, &mut actions);
                self.access_count(body, &copy.dst, Some(&copy.count), true, &mut actions);
                self.escape_idata(&copy.src, &mut actions);
                self.transfer_tags(
                    body,
                    &[(&copy.src, &copy.dst)],
                    Some(&copy.count),
                    &mut actions,
                    &mut after,
                );
            }
            StatementKind::StorageDead(local) if self.dead_at_storage_dead.contains(local) => {
                // Nothing else holds this reference's tag (see `dead_at_storage_dead`): drop it,
                // as a returning function drops its own. The library only drops the last tag, and
                // keeps it if it was stored or exposed.
                if let Some(tag_local) = self.tags.get(&(*local, vec![])).copied() {
                    after.push(Action::DropTag { tag_local });
                }
            }
            StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(operand)) => {
                self.read_operand(body, operand, &mut actions);
            }
            // Miri evaluates the place without reading it. rustc removes `PlaceMention` unless
            // `-Zmir-preserve-ub`, which Kani does not pass: `let _ = *p;` is not seen yet.
            StatementKind::PlaceMention(place) => self.eval_place(body, place, &mut actions),
            StatementKind::StorageLive(local) if self.union_locals.contains(local) => {
                after.push(Action::UnionObject { local: *local });
            }
            // `FakeRead` has no semantics in Miri.
            StatementKind::FakeRead(..)
            | StatementKind::StorageLive(_)
            | StatementKind::StorageDead(_)
            | StatementKind::StorageAlloc(_)
            | StatementKind::AscribeUserType { .. }
            | StatementKind::Coverage(_)
            | StatementKind::ConstEvalCounter
            | StatementKind::Nop => {}
        }
        (actions, after)
    }

    /// The instrumentation before and after a terminator.
    /// `reached` is the set of locals a pointer may reach where a call runs
    /// (`reached_locals_at_calls`).
    fn terminator_actions(
        &self,
        body: &mut MutableBody,
        kind: &TerminatorKind,
        span: rustc_public::ty::Span,
        reached: &HashSet<Local>,
    ) -> (Vec<Action>, Vec<Action>) {
        let mut before = vec![];
        let mut after = vec![];
        match kind {
            TerminatorKind::Call { func, args, destination, target, .. } => {
                // The hooks of footprint contracts are not calls of the program: they become the
                // footprint's events, with footprints enabled, and nothing otherwise.
                if let Some(instance) = direct_callee(body, func)
                    && let Ok(KaniFunction::Model(
                        model @ (KaniModel::FootprintItem
                        | KaniModel::FootprintMark
                        | KaniModel::FootprintKeepSource
                        | KaniModel::FootprintKeepWhere
                        | KaniModel::FootprintKept
                        | KaniModel::FootprintKeepStub),
                    )) = KaniFunction::try_from(instance)
                {
                    if self.fp.enabled {
                        before.extend(self.footprint_actions(body, model, args));
                    }
                    return (before, after);
                }
                // The intrinsic `black_box` returns its argument: Miri copies it into the
                // destination (`copy_op` in rustc_const_eval's `intrinsics.rs`) under the default
                // retag mode, so it retags the references and `Box`es in it as a copy with a
                // retag does. Its instrumentation is that copy's: a child tag of the argument's,
                // which an access through the argument's tag after the call can disable.
                if target.is_some()
                    && intrinsic_name(body, func).as_deref() == Some("black_box")
                    && let [arg] = args.as_slice()
                {
                    let copy = StatementKind::Assign(
                        destination.clone(),
                        Rvalue::Use(arg.clone(), rustc_public::mir::WithRetag::Yes),
                    );
                    return self.statement_actions(body, &copy);
                }
                // Miri evaluates the destination, then the callee, then the arguments
                // (`eval_terminator`, `eval_callee_and_args`).
                self.eval_place(body, destination, &mut before);
                self.read_operand(body, func, &mut before);
                for arg in args {
                    self.read_operand(body, arg, &mut before);
                }
                self.atomic_load_writable(body, func, args, &mut before);
                if let Some(name) = intrinsic_name(body, func) {
                    self.intrinsic_accesses(body, &name, args, &mut before);
                    match name.as_str() {
                        "copy" | "copy_nonoverlapping" => self.transfer_tags(
                            body,
                            &[(&args[0], &args[1])],
                            Some(&args[2]),
                            &mut before,
                            &mut after,
                        ),
                        "typed_swap_nonoverlapping" => {
                            self.transfer_tags(
                                body,
                                &[(&args[0], &args[1]), (&args[1], &args[0])],
                                None,
                                &mut before,
                                &mut after,
                            );
                            // Miri swaps with typed copies validated under the default retag
                            // mode (`typed_swap_nonoverlapping_intrinsic`), which retag the
                            // references and `Box`es of both values in their new places (the
                            // value of the first one twice, through a temporary; the second retag
                            // of a fresh tag changes nothing another access could see).
                            for arg in &args[..2] {
                                self.retag_pointee_in_memory(body, arg, &mut after);
                            }
                        }
                        // A read-modify-write of an atomic leaves in memory a value it computed
                        // from the old one and its operand, which no store site sees (the escape
                        // bit's): a pointer's is unknown, and an integer word is read as a pointer
                        // once written.
                        name if is_atomic_rmw(name) => self.escape_rmw(body, &args[0], &mut after),
                        _ => {}
                    }
                }
                // CBMC havocs what a loop contract assigns when the loop starts, after its head
                // registers the contract; a C function may write any memory.
                let writes_uninstrumented = self.is_loop_contract_register(body, func)
                    || direct_callee(body, func).is_some_and(|instance| {
                        instance.is_foreign_item() && rust_alloc_fn(instance).is_none()
                    });
                if writes_uninstrumented {
                    let forget = if self.is_loop_contract_register(body, func) {
                        Action::ForgetContract
                    } else {
                        Action::ForgetAll
                    };
                    before.push(forget.clone());
                    if target.is_some() {
                        after.push(forget);
                    }
                }
                if let Some(instance) = direct_callee(body, func)
                    && instance.is_foreign_item()
                    && rust_alloc_fn(instance).is_none()
                {
                    self.foreign_accesses(instance, args, destination, &mut before, &mut after);
                }
                // `kani::internal::untracked_deref(p)` (a hook, with no MIR) is `copy *p`, which
                // function contracts use to name a modifies target: its result has the tags
                // of `*p`.
                if let Some(instance) = direct_callee(body, func)
                    && KaniFunction::try_from(instance)
                        == Ok(KaniFunction::Hook(KaniHook::UntrackedDeref))
                    && let Some(Operand::Copy(ptr) | Operand::Move(ptr)) = args.first()
                {
                    // The contract macros pass `&target`, a reference they create in a clause
                    // (through reborrows and copies): the copied place is `target` itself.
                    let def_of = |local: Local| {
                        body.blocks().iter().flat_map(|block| &block.statements).find_map(|stmt| {
                            match &stmt.kind {
                                StatementKind::Assign(lhs, rvalue)
                                    if lhs.local == local && lhs.projection.is_empty() =>
                                {
                                    Some(rvalue.clone())
                                }
                                _ => None,
                            }
                        })
                    };
                    let mut referent = None;
                    let mut current = ptr.clone();
                    for _ in 0..8 {
                        if !current.projection.is_empty() {
                            break;
                        }
                        match def_of(current.local) {
                            Some(Rvalue::Ref(_, _, place) | Rvalue::AddressOf(_, place)) => {
                                match place.projection.as_slice() {
                                    // A reborrow `&*p`: follow `p`.
                                    [ProjectionElem::Deref] => current = Place::from(place.local),
                                    _ => {
                                        referent = Some(place);
                                        break;
                                    }
                                }
                            }
                            Some(Rvalue::Use(Operand::Copy(place) | Operand::Move(place), _)) => {
                                current = place
                            }
                            _ => break,
                        }
                    }
                    let pointee = referent.unwrap_or_else(|| {
                        let mut pointee = ptr.clone();
                        pointee.projection.push(ProjectionElem::Deref);
                        pointee
                    });
                    let copy = StatementKind::Assign(
                        destination.clone(),
                        Rvalue::Use(Operand::Copy(pointee), rustc_public::mir::WithRetag::No),
                    );
                    let (copy_before, copy_after) = self.statement_actions(body, &copy);
                    after.extend(copy_before.into_iter().chain(copy_after).filter(|action| {
                        matches!(action, Action::SetTag { .. } | Action::SetTags { .. })
                    }));
                }
                // A contract clause is a specification: the checks neither check it nor let it
                // change their state (see `aliasing_spec`).
                if let Some(instance) = direct_callee(body, func) {
                    match KaniFunction::try_from(instance) {
                        // A direct call of `enter_contract_clause` turns no specification mode
                        // on: the loop contract macros bracket the evaluation of a loop
                        // contract's clauses in the function with it (and `exit_contract_clause`)
                        // for the clause effect check, and the checks check that code as the
                        // program's, as before those brackets; only the invariant is a
                        // specification (`run_loop_contract_fn`). Kani's own calls are in
                        // functions that are not instrumented.
                        Ok(KaniFunction::Model(KaniModel::EnterContractClause)) => {}
                        // The end of a clause guard's bracket (`ContractClauseGuard::drop`); the
                        // end of a loop contract macro's bracket turns nothing off.
                        Ok(KaniFunction::Model(KaniModel::ExitContractClause)) => {
                            if !from_kani_macros(self.tcx, span) {
                                before.push(Action::Spec { enter: false })
                            }
                        }
                        // The bracket of a clause that the contract macros write (Kani's
                        // functions are not instrumented, so the call of
                        // `enter_contract_clause` inside it is not seen). Only the contract macros
                        // may bracket code as a clause: user code that does would turn the checks
                        // off there.
                        Ok(KaniFunction::Model(KaniModel::EnterContractClauseGuard)) => {
                            if !from_kani_macros(self.tcx, span) {
                                before.push(Action::Unsupported {
                                    msg: MSG_CLAUSE_GUARD.to_string(),
                                });
                            }
                            after.push(Action::Spec { enter: true })
                        }
                        _ => {}
                    }
                }
                // A function contract that replaces a call havocs what the function modifies
                // with `kani::internal::write_any` (replaced by the `write_any_*` models, which
                // the checks do not instrument): it writes the pointee through the pointer's tag,
                // and leaves no tags in it.
                if let Some(instance) = direct_callee(body, func)
                    && matches!(
                        KaniFunction::try_from(instance),
                        Ok(KaniFunction::Intrinsic(KaniIntrinsic::WriteAny)
                            | KaniFunction::Model(
                                KaniModel::WriteAnySlim
                                    | KaniModel::WriteAnyRaw
                                    | KaniModel::WriteAnySlice
                                    | KaniModel::WriteAnyStr
                            ))
                    )
                    && let Some(Operand::Copy(ptr) | Operand::Move(ptr)) = args.first()
                {
                    let tag = self.operand_tag(&args[0]);
                    let mut pointee = ptr.clone();
                    pointee.projection.push(ProjectionElem::Deref);
                    // In a footprint stub, the footprint's accesses are the function's whole
                    // effect on the borrow state: the havoc writes values only. Those stand for
                    // whatever the function stored, pointers included, for the escape bit
                    // (`Action::FpHavoc`).
                    if self.fp.stub.is_none() {
                        before.push(Action::Access {
                            place: pointee,
                            tag,
                            is_write: true,
                            guard: vec![],
                        });
                    } else if self.pass.footprints_ungated {
                        before.push(Action::FpHavoc { ptr: args[0].clone() });
                    }
                    // The models write through code that the checks instrument, without the
                    // pointer's tag: they run in specification mode, since the write is checked
                    // here.
                    before.push(Action::Spec { enter: true });
                    after.push(Action::Spec { enter: false });
                    after.push(Action::ForgetTags { ptr: args[0].clone() });
                }
                // `realloc` moves the bytes of the block, with the provenance of the pointers in
                // them, to the new one: read the tags of its first words before the call (and
                // its deallocation), and store them in the new block after it (below).
                let realloc_tags = match direct_callee(body, func) {
                    Some(instance)
                        if rust_alloc_fn(instance) == Some("__rust_realloc")
                            && target.is_some() =>
                    {
                        let span = body.blocks()[0].terminator.source_info.span;
                        let tags_local =
                            body.new_local(Ty::unsigned_ty(UintTy::U64), span, Mutability::Mut);
                        before.push(Action::ReadTags {
                            ptr: raw_ptr_arg(&args[0], body.locals()),
                            count: args[1].clone(),
                            elem: Ty::unsigned_ty(UintTy::U8),
                            tags_local,
                        });
                        Some(tags_local)
                    }
                    _ => None,
                };
                if let Some(instance) = direct_callee(body, func)
                    && matches!(rust_alloc_fn(instance), Some("__rust_dealloc" | "__rust_realloc"))
                {
                    before.push(Action::Dealloc {
                        ptr: raw_ptr_arg(&args[0], body.locals()),
                        tag: self.operand_tag(&args[0]),
                        size: args[1].clone(),
                    });
                }
                // A new heap object starts with the shadow memory of global objects, whose words
                // that no store wrote hold the root tag (a global's initial pointers point to their
                // targets with their roots, `AliasingShadowDecl`): the allocation forgets it, so that
                // a pointer read from memory the program never wrote there (or that `realloc`
                // copied without its tag) has the unknown tag.
                if let Some(instance) = direct_callee(body, func)
                    && matches!(
                        rust_alloc_fn(instance),
                        Some("__rust_alloc" | "__rust_alloc_zeroed" | "__rust_realloc")
                    )
                    && target.is_some()
                {
                    after.push(Action::ForgetTags { ptr: Operand::Copy(destination.clone()) });
                    if let Some(tags_local) = realloc_tags {
                        after.push(Action::WriteTags {
                            src: Operand::Copy(destination.clone()),
                            dst: Operand::Copy(destination.clone()),
                            count: args[3].clone(),
                            elem: Ty::unsigned_ty(UintTy::U8),
                            tags_local,
                            from_copy: false,
                        });
                    }
                }
                // Tags go through the call buffer keyed by the callee, by the trait method for a
                // call through `dyn`, or by the address of the function for a call through a
                // function pointer. The fallback body of an intrinsic that Kani compiles is a
                // callee too.
                let direct = direct_callee(body, func);
                let dyn_method =
                    if direct.is_none() { virtual_method_id(self.tcx, body, func) } else { None };
                let callee = match (direct.or_else(|| fallback_callee(body, func)), dyn_method) {
                    (Some(instance), _) => Some(CallKey::Id(instance_id(instance))),
                    (None, Some(method)) => Some(CallKey::Id(method)),
                    (None, None) if is_fn_ptr(func.ty(body.locals()).unwrap()) => {
                        let span = body.blocks()[0].terminator.source_info.span;
                        let local =
                            body.new_local(Ty::unsigned_ty(UintTy::U64), span, Mutability::Mut);
                        let sig = self.fn_sig_key(func.ty(body.locals()).unwrap());
                        let func = match func {
                            Operand::Move(place) => Operand::Copy(place.clone()),
                            other => other.clone(),
                        };
                        before.push(Action::FnAddr { local, func });
                        Some(CallKey::Addr { local, sig })
                    }
                    (None, None) => None,
                };
                // In the proof of a footprint, a call through a function pointer or `dyn` calls
                // what the harness chose, and other callers may pass other functions.
                if self.fp.proof_unit
                    && (fn_def(body, func).is_none()
                        || virtual_method_id(self.tcx, body, func).is_some())
                {
                    before.push(Action::FpIndirect { drop: false });
                }
                // So does `drop_in_place` of a type that may hold a trait object: its drop glue
                // calls the object's drop through the vtable, which is not a `Virtual` callee.
                if self.fp.proof_unit
                    && is_drop_in_place(self.tcx, body, func)
                    && drop_in_place_ty(self.tcx, body, func)
                        .is_none_or(|ty| may_drop_dyn(self.tcx, ty))
                {
                    before.push(Action::FpIndirect { drop: true });
                }
                // A call through `dyn` that passes the receiver by value (a trait object, which
                // holds no tracked pointer) runs the method's vtable shim, whose first argument
                // is a raw pointer to the receiver: Miri passes the receiver's address, with the
                // provenance of the pointer it is reached through. Listing that tag first keeps
                // the shim's slots aligned with the caller's: without it, the shim would give
                // each pointer in the other arguments the tag of the one after it.
                let receiver_tag = match args.first() {
                    Some(Operand::Copy(place) | Operand::Move(place))
                        if dyn_method.is_some()
                            && !self.is_sized(place.ty(body.locals()).unwrap()) =>
                    {
                        Some(self.place_tag(body, place).unwrap_or(TagValue::Const(UNKNOWN_TAG)))
                    }
                    _ => None,
                };
                // The arguments the callee declares at another type are retagged at the caller's
                // type first, and the callee gets the new tags (`caller_type_retags`).
                let caller_retags = self.caller_type_retags(body, func, args, &mut before);
                let caller_retags_ref = &caller_retags;
                let tags: Vec<_> = receiver_tag
                    .into_iter()
                    .chain(args.iter().enumerate().flat_map(|(index, arg)| {
                        self.flat_paths(arg.ty(body.locals()).unwrap()).into_iter().map(
                            move |path| match caller_retags_ref.iter().find(
                                |(arg_index, arg_path, _)| *arg_index == index && *arg_path == path,
                            ) {
                                Some((.., tag_local)) => TagValue::Local(*tag_local),
                                None => self.operand_subtag(arg, &path),
                            },
                        )
                    }))
                    .take(MAX_ARG_TAGS)
                    .collect();
                if !tags.is_empty() {
                    match &callee {
                        Some(callee) => {
                            before.push(Action::PushCall { callee: callee.clone(), tags })
                        }
                        None if fn_def(body, func).is_none() => {
                            before.push(Action::PushCall { callee: CallKey::Id(0), tags: vec![] })
                        }
                        None => {}
                    }
                }
                // The places passed in place are protected while the callee runs, after the
                // arguments are read (and their tags passed); the protectors end where the call
                // returns, before the returned value is written.
                let in_place_tags =
                    self.in_place_protections(body, func, args, destination, reached, &mut before);
                if target.is_some() {
                    after.splice(
                        0..0,
                        caller_retags
                            .iter()
                            .map(|(.., tag_local)| tag_local)
                            .chain(&in_place_tags)
                            .map(|tag_local| Action::EndInPlaceProtector { tag_local: *tag_local }),
                    );
                    let is_allocator = direct_callee(body, func).is_some_and(|instance| {
                        matches!(
                            rust_alloc_fn(instance),
                            Some("__rust_alloc" | "__rust_alloc_zeroed" | "__rust_realloc")
                        )
                    });
                    let dest_ty = destination.ty(body.locals()).unwrap();
                    let dest_paths = self.flat_paths(dest_ty);
                    let targets: Vec<(usize, Local)> = path_key(destination)
                        .map(|(local, prefix)| {
                            self.flat_paths(dest_ty)
                                .into_iter()
                                .enumerate()
                                .filter_map(|(index, path)| {
                                    let mut full = prefix.clone();
                                    full.extend(path);
                                    self.tags.get(&(local, full)).map(|tag| (index, *tag))
                                })
                                .collect()
                        })
                        .unwrap_or_default();
                    let dest_targets = targets.clone();
                    // In the proof of a footprint, no tag of the caller is above a new allocation
                    // (`watched_fp_alloc`: the havoc of the caller's state filled no slot there).
                    if is_allocator && self.fp.proof_unit {
                        let is_realloc = direct_callee(body, func).is_some_and(|instance| {
                            rust_alloc_fn(instance) == Some("__rust_realloc")
                        });
                        let size = if is_realloc { args[3].clone() } else { args[0].clone() };
                        after.push(Action::FpAlloc {
                            ptr: Operand::Copy(destination.clone()),
                            size,
                        });
                    }
                    if let Some(tag_local) = self.dest_tag(destination)
                        && (is_allocator || provenance_intrinsic(body, func))
                    {
                        // A new allocation has the allocation's root tag; pointer arithmetic
                        // keeps the provenance of its pointer operand.
                        let value = if is_allocator {
                            TagValue::Const(ROOT_TAG)
                        } else {
                            self.operand_tag(&args[0])
                        };
                        after.push(Action::SetTag { tag_local, value });
                    } else if let Some(tag_local) = self.dest_tag(destination)
                        && direct_callee(body, func).is_some_and(|instance| {
                            KaniFunction::try_from(instance)
                                == Ok(KaniFunction::Model(KaniModel::FootprintGen))
                        })
                    {
                        // A pointer of the generated pointer harness: the argument it kept, with
                        // the argument's tag, or a pointer into its buffer, with the buffer's
                        // (`watched_fp_gen_tag`). With an unknown tag, the proof's call could not
                        // be checked against the harness's state.
                        after.push(Action::FpGenTag {
                            tag_local,
                            result: Operand::Copy(destination.clone()),
                            buf: args[1].clone(),
                            arg_tag: self.operand_tag(&args[0]),
                            buf_tag: self.operand_tag(&args[1]),
                        });
                    } else if let Some(callee) = &callee {
                        let (taken, unknown): (Vec<_>, Vec<_>) =
                            targets.into_iter().partition(|(index, _)| *index < MAX_RET_TAGS);
                        if !taken.is_empty() {
                            after.push(Action::TakeRets { callee: callee.clone(), targets: taken });
                        }
                        let assignments: Vec<_> = unknown
                            .into_iter()
                            .map(|(_, tag)| (tag, TagValue::Const(UNKNOWN_TAG)))
                            .collect();
                        if !assignments.is_empty() {
                            after.push(Action::SetTags { assignments });
                        }
                    } else {
                        let assignments: Vec<_> = targets
                            .into_iter()
                            .map(|(_, tag)| (tag, TagValue::Const(UNKNOWN_TAG)))
                            .collect();
                        if !assignments.is_empty() {
                            after.push(Action::SetTags { assignments });
                        }
                    }
                    // A destination in memory gets the returned tags in shadow memory.
                    let dest_in_memory = self.is_memory(destination) && self.is_sized(dest_ty);
                    let mut ret_tags = vec![];
                    if dest_in_memory {
                        let span = body.blocks()[0].terminator.source_info.span;
                        let paths = self.flat_paths(dest_ty);
                        if is_pointer(dest_ty) && is_allocator {
                            ret_tags.push((vec![], TagValue::Const(ROOT_TAG)));
                        } else if is_pointer(dest_ty) && provenance_intrinsic(body, func) {
                            let tag = self.operand_tag(&args[0]);
                            ret_tags.push((vec![], self.read_tag_before(body, tag, &mut before)));
                        } else if let Some(callee) = &callee {
                            let mut targets = vec![];
                            for (index, path) in paths.into_iter().enumerate().take(MAX_RET_TAGS) {
                                let tag_local = body.new_local(
                                    Ty::unsigned_ty(UintTy::U8),
                                    span,
                                    Mutability::Mut,
                                );
                                targets.push((index, tag_local));
                                ret_tags.push((path, TagValue::Local(tag_local)));
                            }
                            if !targets.is_empty() {
                                after.push(Action::TakeRets { callee: callee.clone(), targets });
                            }
                        }
                    }
                    self.write(body, destination, &mut after);
                    // The destination's tags after the call, for its retags at the caller's type:
                    // the tag locals that took the returned tags, in memory or not.
                    let dest_tags: Vec<(Vec<PathElem>, Local)> = if dest_in_memory {
                        ret_tags
                            .iter()
                            .filter_map(|(path, tag)| match tag {
                                TagValue::Local(local) => Some((path.clone(), *local)),
                                _ => None,
                            })
                            .collect()
                    } else {
                        dest_targets
                            .iter()
                            .map(|(index, local)| (dest_paths[*index].clone(), *local))
                            .collect()
                    };
                    self.caller_return_retags(body, func, destination, &dest_tags, &mut after);
                    if dest_in_memory {
                        self.store_tags(destination, dest_ty, ret_tags, &mut after);
                    }
                    // References created only to be passed to this call: once it returns, nothing
                    // reaches them unless the callee returned, stored or exposed them, which the
                    // library checks. Last created first, since only the last tag can be dropped.
                    // Not if the result holds pointers: taking the returned tags (above) ends the
                    // library's record of them, so a returned reference would lose its tag.
                    let returns_pointers = !self.flat_paths(dest_ty).is_empty();
                    let mut temps: Vec<Local> = args
                        .iter()
                        .filter_map(|arg| match arg {
                            Operand::Move(place) if place.projection.is_empty() => {
                                Some(place.local)
                            }
                            _ => None,
                        })
                        .filter(|local| !returns_pointers && self.dead_after_call.contains(local))
                        .filter_map(|local| self.tags.get(&(local, vec![])).copied())
                        .collect();
                    temps.reverse();
                    // The tags of the places passed in place, which nothing holds, were created
                    // after those references: they go first. The arguments' retags at the
                    // caller's type come between: the callee may have returned pointers derived
                    // from them, as from those references.
                    let caller_retag_tags: Vec<Local> = caller_retags
                        .iter()
                        .rev()
                        .map(|(.., tag_local)| *tag_local)
                        .filter(|_| !returns_pointers)
                        .collect();
                    for tag_local in
                        in_place_tags.iter().rev().chain(&caller_retag_tags).chain(&temps)
                    {
                        after.push(Action::DropTag { tag_local: *tag_local });
                    }
                }
            }
            TerminatorKind::Drop { place, .. } => {
                // Dropping passes `&mut place` to the drop glue: a reborrow, which reads the
                // place, then a call. The glue's own accesses are checked through the new tag.
                self.eval_place(body, place, &mut before);
                self.read(body, place, &mut before);
                let ty = place.ty(body.locals()).unwrap();
                // In the proof of a footprint, a drop that may drop a trait object calls that
                // object's drop through its vtable: the harness chose it; callers may pass others.
                if self.fp.proof_unit && may_drop_dyn(self.tcx, ty) {
                    before.push(Action::FpIndirect { drop: true });
                }
                let drop_glue = Instance::resolve_drop_in_place(ty);
                // A local whose address is not otherwise taken is only reached through this
                // reference, a child of its allocation's root.
                let parent = self.place_tag(body, place).unwrap_or(TagValue::Const(ROOT_TAG));
                // The drop glue gets the address of a local that is not otherwise in memory: the
                // local's value reaches memory, and the glue reads its pointers from there.
                if !self.is_memory(place) && self.is_sized(ty) {
                    let tags: Vec<_> = self
                        .flat_paths(ty)
                        .into_iter()
                        .map(|suffix| {
                            let tag = self.place_ptr_tag(place, &suffix);
                            (suffix, tag)
                        })
                        .collect();
                    if self.stores_value(ty, &tags) {
                        self.store_tags(place, ty, tags, &mut before);
                    }
                }
                before.push(Action::DropRetag {
                    place: place.clone(),
                    parent,
                    callee: drop_retag_callee(self.tcx, ty, drop_glue),
                });
            }
            TerminatorKind::SwitchInt { discr: operand, .. }
            | TerminatorKind::Assert { cond: operand, .. } => {
                self.read_operand(body, operand, &mut before)
            }
            TerminatorKind::Return => {
                // A body that brackets contract clauses returns with every bracket closed.
                if let Some(depth) = self.spec_depth {
                    before.push(Action::SpecBalance { depth });
                }
                // A footprint stub returns after its gate and its keeps, and a proof's check
                // closure after its end check.
                if let (Some(gate), Some(keeps)) = (self.fp_gate_ran, self.fp_keeps_ran) {
                    before.push(Action::FpReturnCheck {
                        flags: vec![gate, keeps],
                        msg: MSG_FP_STUB_EARLY_RETURN,
                    });
                }
                if let Some(end) = self.fp_end_ran {
                    before.push(Action::FpReturnCheck {
                        flags: vec![end],
                        msg: MSG_FP_PROOF_EARLY_RETURN,
                    });
                }
                // The return of a footprint stub, in the ungated mode: the escape bit forgets what
                // the frames of the stub stored (`Action::FpEscapeRestore`).
                if self.stub_start && self.pass.footprints_ungated {
                    before.push(Action::FpEscapeRestore);
                }
                // The return of a footprint stub, after its postconditions: see `FpMark` 3.
                if self.fp.stub.is_some() {
                    before.push(Action::FpCover {
                        returned: true,
                        site: format!("inside the stub `{}`", self.name),
                    });
                }
                let tags: Vec<_> = self
                    .flat_paths(body.locals()[0].ty)
                    .into_iter()
                    .take(MAX_RET_TAGS)
                    .map(|path| self.place_ptr_tag(&Place::from(0), &path))
                    .collect();
                // The function whose footprint the unit proves: at its top-level return, its
                // protector ends run in assume mode; then the harness goes on, from its own state
                // where the call left the tracked byte alone and failing as undecided at the byte
                // otherwise, with the returned pointers' bits forgotten (`watched_fp_leave`, after
                // the return's record of them).
                // The result of the function whose footprint the unit proves, in the ungated mode:
                // a value of its type, which its stubs' havoc stands for (a caller would see the
                // body's invalid value, and the default checks report some of its uses, such as an
                // unreachable arm). Where the checks cannot tell its values, its stubs stay gated
                // (`stub_havoc_complete`).
                if self.fp.target
                    && self.pass.footprints_ungated
                    && value_check(self.tcx, body.locals()[0].ty, false) == ValueCheck::Exact
                {
                    before.push(Action::FpResultValid);
                }
                if self.fp.target {
                    before.push(Action::FpAssume { on: true });
                }
                for tag_local in &self.protector_tags {
                    before.push(Action::EndProtector { tag_local: *tag_local });
                }
                if self.fp.target {
                    before.push(Action::FpAssume { on: false });
                    before.push(Action::FpProofReturned);
                }
                if !tags.is_empty() || self.frame_count.is_some() {
                    before.push(Action::Return { tags, fresh: self.ret_fresh.clone() });
                }
                if self.fp.target {
                    before.push(Action::FpLeave);
                }
            }
            TerminatorKind::Goto { .. }
            | TerminatorKind::Resume
            | TerminatorKind::Abort
            | TerminatorKind::Unreachable
            | TerminatorKind::InlineAsm { .. } => {}
        }
        (before, after)
    }

    fn insert(
        &self,
        body: &mut MutableBody,
        action: Action,
        source: &mut SourceInstruction,
        position: InsertPosition,
    ) {
        let span = source.span(body.blocks());
        match action {
            Action::Access { place, tag, is_write, guard } => {
                let ty = place.ty(body.locals()).unwrap();
                let model = if self.is_sized(ty) {
                    KaniModel::AliasingAccess
                } else {
                    KaniModel::AliasingAccessUnsized
                };
                let enabled = self.guard_operand(body, &guard, source, position);
                let ptr = self.address_of(body, place, source, position);
                let code = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not);
                let access = self.model(model, vec![ty]);
                let mut args = vec![
                    enabled,
                    self.tag_operand(body, tag.clone(), source, position),
                    Operand::Move(Place::from(ptr)),
                    bool_operand(is_write, span),
                ];
                self.push_wild_hint(&mut args, &tag, span);
                body.insert_call(&access, source, position, args, Place::from(code));
                self.insert_access_checks(body, code, is_write, source, position);
                self.insert_read_only_check(body, code, is_write, source, position);
            }
            Action::AccessCount { ptr, tag, count, elem, is_write } => {
                let ptr = self.raw_ptr_operand(body, ptr, elem, source, position);
                let code = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not);
                let access = self.model(KaniModel::AliasingAccessCount, vec![elem]);
                let mut args = vec![
                    self.tag_operand(body, tag.clone(), source, position),
                    ptr,
                    count,
                    bool_operand(is_write, span),
                ];
                self.push_wild_hint(&mut args, &tag, span);
                body.insert_call(&access, source, position, args, Place::from(code));
                self.insert_access_checks(body, code, is_write, source, position);
                self.insert_read_only_check(body, code, is_write, source, position);
            }
            Action::AtomicLoadWritable { ptr, elem } => {
                let ptr = self.raw_ptr_operand(body, ptr, elem, source, position);
                let code = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not);
                let model = self.model(KaniModel::AliasingAtomicLoadWritable, vec![elem]);
                body.insert_call(&model, source, position, vec![ptr], Place::from(code));
                // Its result depends only on the memory loaded from, not on the monitor's state,
                // and no monitor wrapper returns it, so pruning never drops it.
                self.insert_ub_check(
                    body,
                    code,
                    ACCESS_READ_ONLY,
                    MSG_READ_ONLY_ATOMIC_LOAD,
                    source,
                    position,
                );
            }
            Action::AccessStrlen { ptr, tag, count } => {
                let elem = Ty::unsigned_ty(UintTy::U8);
                let ptr = self.raw_ptr_operand(body, ptr, elem, source, position);
                let one = body.new_uint_operand(1, UintTy::Usize, span);
                let count = body.insert_binary_op(
                    BinOp::AddUnchecked,
                    Operand::Copy(count),
                    one,
                    source,
                    position,
                );
                let code = body.new_local(elem, span, Mutability::Not);
                let access = self.model(KaniModel::AliasingAccessCount, vec![elem]);
                let mut args = vec![
                    self.tag_operand(body, tag.clone(), source, position),
                    ptr,
                    Operand::Move(Place::from(count)),
                    bool_operand(false, span),
                ];
                self.push_wild_hint(&mut args, &tag, span);
                body.insert_call(&access, source, position, args, Place::from(code));
                self.insert_access_checks(body, code, false, source, position);
            }
            Action::AccessBytes { place, offset, size, tag, is_write } => {
                let base = self.byte_address(body, place, source, position);
                let offset = body.new_uint_operand(offset as u128, UintTy::Usize, span);
                let ptr = body.insert_binary_op(BinOp::Offset, base, offset, source, position);
                let elem = Ty::unsigned_ty(UintTy::U8);
                let code = body.new_local(elem, span, Mutability::Not);
                let access = self.model(KaniModel::AliasingAccessCount, vec![elem]);
                let mut args = vec![
                    self.tag_operand(body, tag.clone(), source, position),
                    Operand::Move(Place::from(ptr)),
                    body.new_uint_operand(size as u128, UintTy::Usize, span),
                    bool_operand(is_write, span),
                ];
                self.push_wild_hint(&mut args, &tag, span);
                body.insert_call(&access, source, position, args, Place::from(code));
                self.insert_access_checks(body, code, is_write, source, position);
                self.insert_read_only_check(body, code, is_write, source, position);
            }
            Action::CastPtr { dest, ptr, pointee } => {
                // A raw pointer with the address and metadata of `ptr` (a reference, or the raw
                // pointer of a `Box`), then a cast to the pointee type of the retag.
                let ptr_ty = ptr.ty(body.locals()).unwrap();
                let raw = if ptr_ty.kind().is_raw_ptr() {
                    Operand::Copy(ptr)
                } else {
                    let referent = ptr_ty.kind().builtin_deref(true).unwrap().ty;
                    let raw = body.insert_assignment(
                        Rvalue::Cast(
                            CastKind::Transmute,
                            Operand::Copy(ptr),
                            Ty::new_ptr(referent, Mutability::Not),
                        ),
                        source,
                        position,
                    );
                    Operand::Move(Place::from(raw))
                };
                let cast = body.insert_ptr_cast(raw, pointee, Mutability::Not, source, position);
                body.assign_to(
                    Place::from(dest),
                    Rvalue::Use(Operand::Move(Place::from(cast)), rustc_public::mir::WithRetag::No),
                    source,
                    position,
                );
            }
            Action::Expose { tag, ptr } => {
                let expose = self.model(KaniModel::AliasingExpose, vec![]);
                let ptr =
                    self.raw_ptr_operand(body, ptr, Ty::unsigned_ty(UintTy::U8), source, position);
                let args = vec![self.tag_operand(body, tag, source, position), ptr];
                let ret = unit_place(body, span);
                body.insert_call(&expose, source, position, args, ret);
            }
            Action::StorageEnd { local } => {
                let ptr = self.byte_address(body, Place::from(local), source, position);
                let expose = self.model(KaniModel::AliasingExpose, vec![]);
                let tag = self.tag_operand(body, TagValue::Const(UNKNOWN_TAG), source, position);
                let ret = unit_place(body, span);
                body.insert_call(&expose, source, position, vec![tag, ptr], ret);
            }
            Action::Dealloc { ptr, tag, size } => {
                let ptr_ty = ptr.ty(body.locals()).unwrap();
                let u8_ptr = Ty::new_ptr(Ty::unsigned_ty(UintTy::U8), Mutability::Not);
                let ptr = if ptr_ty == u8_ptr {
                    ptr
                } else {
                    let cast = body.insert_ptr_cast(
                        ptr,
                        Ty::unsigned_ty(UintTy::U8),
                        Mutability::Not,
                        source,
                        position,
                    );
                    Operand::Move(Place::from(cast))
                };
                let code = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not);
                let dealloc = self.model(KaniModel::AliasingDealloc, vec![]);
                let mut args =
                    vec![self.tag_operand(body, tag.clone(), source, position), ptr, size];
                self.push_wild_hint(&mut args, &tag, span);
                body.insert_call(&dealloc, source, position, args, Place::from(code));
                // Deallocating writes through the pointer, and read-only memory cannot be
                // deallocated (`ACCESS_READ_ONLY`).
                self.insert_access_checks(body, code, true, source, position);
                self.insert_ub_check(
                    body,
                    code,
                    ACCESS_READ_ONLY,
                    MSG_READ_ONLY_DEALLOC,
                    source,
                    position,
                );
                self.insert_ub_check(
                    body,
                    code,
                    ACCESS_PROTECTED_DEALLOC,
                    MSG_DEALLOC_PROTECTED,
                    source,
                    position,
                );
            }
            Action::ClearTags { place } => {
                let ty = place.ty(body.locals()).unwrap();
                let size = ty.layout().unwrap().shape().size.bytes();
                let slot = self.byte_address(body, place, source, position);
                let clear = self.model(KaniModel::AliasingClearTags, vec![]);
                let ret = unit_place(body, span);
                let args = vec![slot, body.new_uint_operand(size as u128, UintTy::Usize, span)];
                body.insert_call(&clear, source, position, args, ret);
            }
            Action::StoreTag { place, tag, guard, outlives_frame } => {
                let enabled = self.guard_operand(body, &guard, source, position);
                let tag = self.tag_operand(body, tag, source, position);
                let slot = self.byte_address(body, place, source, position);
                let store = self.model(KaniModel::AliasingStoreTag, vec![]);
                let ret = unit_place(body, span);
                let args = vec![enabled, slot, tag, bool_operand(outlives_frame, span)];
                body.insert_call(&store, source, position, args, ret);
            }
            Action::FpEscape { place, guard, frame, meta } => {
                let enabled = self.guard_operand(body, &guard, source, position);
                let slot = self.byte_address(body, place, source, position);
                let model = self.model(KaniModel::WatchedFpEscape, vec![]);
                let ret = unit_place(body, span);
                let args = vec![enabled, slot, bool_operand(frame, span), bool_operand(meta, span)];
                body.insert_call(&model, source, position, args, ret);
            }
            Action::FpArgWord { place, word, guard } => {
                let enabled = self.guard_operand(body, &guard, source, position);
                let slot = self.byte_address(body, place, source, position);
                let model = self.model(KaniModel::WatchedFpArgWord, vec![]);
                let ret = unit_place(body, span);
                let word = body.new_uint_operand(word as u128, UintTy::Usize, span);
                body.insert_call(&model, source, position, vec![enabled, slot, word], ret);
            }
            Action::FpHavoc { ptr } => {
                let ptr_ty = ptr.ty(body.locals()).unwrap();
                let pointee = ptr_ty.kind().builtin_deref(true).unwrap().ty;
                let ptr = self.raw_ptr_operand(body, ptr, pointee, source, position);
                let model = self.model(KaniModel::WatchedFpHavoc, vec![pointee]);
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, vec![ptr], ret);
            }
            Action::FpEscapeUnknown { frame } => {
                let model = self.model(KaniModel::WatchedFpEscapeUnknown, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, vec![bool_operand(frame, span)], ret);
            }
            Action::FpEscapeAtCall => {
                let model = self.model(KaniModel::WatchedFpEscapeAtCall, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, vec![], ret);
            }
            Action::FpEscapeRestore => {
                let model = self.model(KaniModel::WatchedFpEscapeRestore, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, vec![], ret);
            }
            Action::FpEscapeKeep { place } => {
                let slot = self.byte_address(body, place, source, position);
                let model = self.model(KaniModel::WatchedFpEscapeKeep, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, vec![slot], ret);
            }
            Action::FpEscapeIdata { ptr } => {
                let src =
                    self.raw_ptr_operand(body, ptr, Ty::unsigned_ty(UintTy::U8), source, position);
                let model = self.model(KaniModel::WatchedFpEscapeIdata, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, vec![src], ret);
            }
            Action::FpEscapeIdataPlace { place } => {
                let src = self.byte_address(body, place, source, position);
                let model = self.model(KaniModel::WatchedFpEscapeIdata, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, vec![src], ret);
            }
            Action::ForgetTags { ptr } => {
                let ptr =
                    self.raw_ptr_operand(body, ptr, Ty::unsigned_ty(UintTy::U8), source, position);
                let forget = self.model(KaniModel::AliasingForgetTags, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&forget, source, position, vec![ptr], ret);
            }
            Action::ReadTags { ptr, count, elem, tags_local } => {
                let ptr = self.raw_ptr_operand(body, ptr, elem, source, position);
                let read = self.model(KaniModel::AliasingReadTags, vec![elem]);
                let args = vec![ptr, count];
                body.insert_call(&read, source, position, args, Place::from(tags_local));
            }
            Action::WriteTags { src, dst, count, elem, tags_local, from_copy } => {
                let src = self.raw_ptr_operand(body, src, elem, source, position);
                let dst = self.raw_ptr_operand(body, dst, elem, source, position);
                let write = self.model(KaniModel::AliasingWriteTags, vec![elem]);
                let ret = unit_place(body, span);
                let args = vec![
                    src,
                    dst,
                    count,
                    Operand::Copy(Place::from(tags_local)),
                    bool_operand(from_copy, span),
                ];
                body.insert_call(&write, source, position, args, ret);
            }
            Action::DropTag { tag_local } => {
                let drop_tag = self.model(KaniModel::AliasingDropTag, vec![]);
                let ret = unit_place(body, span);
                let args = vec![Operand::Copy(Place::from(tag_local))];
                body.insert_call(&drop_tag, source, position, args, ret);
            }
            Action::NoteExposed => {
                let note = self.model(KaniModel::AliasingNoteExposed, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&note, source, position, vec![], ret);
            }
            Action::ForgetAll | Action::ForgetContract => {
                let forget = self.model(KaniModel::AliasingForgetAll, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&forget, source, position, vec![], ret);
            }
            Action::FpGenTag { tag_local, result, buf, arg_tag, buf_tag } => {
                let u8_ty = Ty::unsigned_ty(UintTy::U8);
                let result = self.raw_ptr_operand(body, result, u8_ty, source, position);
                let buf = self.raw_ptr_operand(body, buf, u8_ty, source, position);
                let arg_tag = self.tag_operand(body, arg_tag, source, position);
                let buf_tag = self.tag_operand(body, buf_tag, source, position);
                let model = self.model(KaniModel::WatchedFpGenTag, vec![]);
                body.insert_call(
                    &model,
                    source,
                    position,
                    vec![result, buf, arg_tag, buf_tag],
                    Place::from(tag_local),
                );
            }
            Action::SpecDepth { depth } => {
                let model = self.model(KaniModel::AliasingSpecDepth, vec![]);
                body.insert_call(&model, source, position, vec![], Place::from(depth));
            }
            Action::SpecBalance { depth } => {
                let model = self.model(KaniModel::AliasingSpecDepth, vec![]);
                let now = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not);
                body.insert_call(&model, source, position, vec![], Place::from(now));
                let same = body.insert_binary_op(
                    BinOp::Eq,
                    Operand::Copy(Place::from(now)),
                    Operand::Copy(Place::from(depth)),
                    source,
                    position,
                );
                body.insert_check(
                    &self.pass.unknown_check_type,
                    source,
                    position,
                    Some(same),
                    MSG_SPEC_BALANCE,
                );
            }
            Action::SaveLoopPtrs { saves } => {
                for (ghost, ptr) in saves {
                    let byte = Ty::unsigned_ty(UintTy::U8);
                    // The operands of a clause's binding, which the binding moves after this: read
                    // them as copies, and a constant reference from a local.
                    let ptr = match ptr {
                        Operand::Move(place) => Operand::Copy(place),
                        Operand::Constant(_)
                            if ptr.ty(body.locals()).is_ok_and(|ty| ty.kind().is_ref()) =>
                        {
                            let local = body.insert_assignment(
                                Rvalue::Use(ptr, rustc_public::mir::WithRetag::No),
                                source,
                                position,
                            );
                            Operand::Copy(Place::from(local))
                        }
                        other => other,
                    };
                    let raw = self.raw_ptr_operand(body, ptr, byte, source, position);
                    body.assign_to(
                        Place::from(ghost),
                        Rvalue::Use(raw, rustc_public::mir::WithRetag::No),
                        source,
                        position,
                    );
                }
            }
            Action::ForgetObjects { ptrs, objects, globals, kept } => {
                // The epoch of each kept place's object before the forgets, to tell whether they
                // forget it (`aliasing_loop_kept`).
                let epoch_model = self.model(KaniModel::AliasingLoopEpoch, vec![]);
                let mut epochs = vec![];
                for place in kept {
                    let slot = self.byte_address(body, place.clone(), source, position);
                    let epoch = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Mut);
                    body.insert_call(
                        &epoch_model,
                        source,
                        position,
                        vec![slot],
                        Place::from(epoch),
                    );
                    epochs.push((place, epoch));
                }
                let forget = self.model(KaniModel::AliasingForgetTags, vec![]);
                let mut slots = vec![];
                for ptr in ptrs {
                    let byte = Ty::unsigned_ty(UintTy::U8);
                    slots.push(self.raw_ptr_operand(
                        body,
                        Operand::Copy(ptr),
                        byte,
                        source,
                        position,
                    ));
                }
                for object in objects {
                    slots.push(self.byte_address(body, object, source, position));
                }
                for constant in globals {
                    let ptr = body.insert_assignment(
                        Rvalue::Use(
                            Operand::Constant(ConstOperand {
                                span,
                                user_ty: None,
                                const_: constant,
                            }),
                            rustc_public::mir::WithRetag::No,
                        ),
                        source,
                        position,
                    );
                    let place = Place { local: ptr, projection: vec![ProjectionElem::Deref] };
                    slots.push(self.byte_address(body, place, source, position));
                }
                for slot in slots {
                    let ret = unit_place(body, span);
                    body.insert_call(&forget, source, position, vec![slot], ret);
                }
                let kept_model = self.model(KaniModel::AliasingLoopKept, vec![]);
                for (place, epoch) in epochs {
                    let slot = self.byte_address(body, place, source, position);
                    let ret = unit_place(body, span);
                    body.insert_call(
                        &kept_model,
                        source,
                        position,
                        vec![slot, Operand::Copy(Place::from(epoch))],
                        ret,
                    );
                }
            }
            Action::UnionObject { local } => {
                let slot = self.byte_address(body, Place::from(local), source, position);
                let mark = self.model(KaniModel::AliasingUnionObject, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&mark, source, position, vec![slot], ret);
            }
            Action::Spec { enter } => {
                let spec = self.model(KaniModel::AliasingSpec, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(
                    &spec,
                    source,
                    position,
                    vec![Operand::Constant(ConstOperand {
                        span,
                        user_ty: None,
                        const_: MirConst::from_bool(enter),
                    })],
                    ret,
                );
            }
            Action::LoopRoots { all, tags, mut objects, globals, globals_write, carried } => {
                let roots = self.model(KaniModel::AliasingLoopRoots, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(
                    &roots,
                    source,
                    position,
                    vec![Operand::Constant(ConstOperand {
                        span,
                        user_ty: None,
                        const_: MirConst::from_bool(all),
                    })],
                    ret,
                );
                let root_tag = self.model(KaniModel::AliasingLoopRootTag, vec![]);
                for (tag, is_write, ptr, exact, parts) in tags {
                    let whole = matches!(&tag, TagValue::Local(local) if carried.contains(local));
                    let tag = self.tag_operand(body, tag, source, position);
                    let bool_operand = |value: bool| {
                        Operand::Constant(ConstOperand {
                            span,
                            user_ty: None,
                            const_: MirConst::from_bool(value),
                        })
                    };
                    let is_write = bool_operand(is_write);
                    // Whether every use of the root is exact (false for a pointer the loop carries,
                    // see `loop_roots`): the watched-tag monitor then lets its writes activate only
                    // the slots above it, and so does the carried roots' clause
                    // (`Action::FpLoopConsistent`, which gets the same flag).
                    let exact_operand = bool_operand(exact);
                    let ret = unit_place(body, span);
                    match (ptr, parts) {
                        // The root counts only at the parts of the pointee the loop uses: one range
                        // for each, at the place's address where the head evaluates the roots.
                        // Never for a pointer the loop carries (see `Action::LoopRoots`).
                        (Some(ptr), Some(parts)) if !whole => {
                            for part in parts {
                                let mut projection = ptr.projection.clone();
                                projection.push(ProjectionElem::Deref);
                                projection.extend(part.projection);
                                let place = Place { local: ptr.local, projection };
                                let pointee = place.ty(body.locals()).unwrap();
                                let raw = body.insert_assignment(
                                    Rvalue::AddressOf(RawPtrKind::Const, place),
                                    source,
                                    position,
                                );
                                let model =
                                    self.model(KaniModel::AliasingLoopRootRange, vec![pointee]);
                                let ret = unit_place(body, span);
                                body.insert_call(
                                    &model,
                                    source,
                                    position,
                                    vec![
                                        tag.clone(),
                                        Operand::Move(Place::from(raw)),
                                        bool_operand(part.is_write),
                                        exact_operand.clone(),
                                    ],
                                    ret,
                                );
                            }
                        }
                        (Some(ptr), _) => {
                            let ptr_ty = ptr.ty(body.locals()).unwrap();
                            let pointee = ptr_ty.kind().builtin_deref(true).unwrap().ty;
                            // A reference's root counts only at its pointee's bytes, and so does a
                            // raw pointer's whose uses are all exact, unless the loop carries the
                            // pointer (see `Action::LoopRoots`).
                            let root = if !whole
                                && (ptr_ty.kind().is_ref() || (exact && ptr_ty.kind().is_raw_ptr()))
                            {
                                KaniModel::AliasingLoopRootRange
                            } else {
                                KaniModel::AliasingLoopRootPtr
                            };
                            let ptr = self.raw_ptr_operand(
                                body,
                                Operand::Copy(ptr),
                                pointee,
                                source,
                                position,
                            );
                            let model = self.model(root, vec![pointee]);
                            body.insert_call(
                                &model,
                                source,
                                position,
                                vec![tag, ptr, is_write, exact_operand],
                                ret,
                            );
                        }
                        (None, _) => body.insert_call(
                            &root_tag,
                            source,
                            position,
                            vec![tag, is_write, exact_operand],
                            ret,
                        ),
                    }
                }
                // A global allocation that a callee accesses directly is an object accessed through
                // its root tag: the place that a constant pointer to it points to.
                for constant in globals {
                    let ptr = body.insert_assignment(
                        Rvalue::Use(
                            Operand::Constant(ConstOperand {
                                span,
                                user_ty: None,
                                const_: constant,
                            }),
                            rustc_public::mir::WithRetag::No,
                        ),
                        source,
                        position,
                    );
                    objects.push((
                        Place { local: ptr, projection: vec![ProjectionElem::Deref] },
                        globals_write,
                    ));
                }
                let root_object = self.model(KaniModel::AliasingLoopRootObject, vec![]);
                for (place, is_write) in objects {
                    let ty = place.ty(body.locals()).unwrap();
                    let size = ty.layout().map_or(0, |layout| layout.shape().size.bytes());
                    let raw = body.insert_assignment(
                        Rvalue::AddressOf(RawPtrKind::Const, place),
                        source,
                        position,
                    );
                    let ptr = body.insert_ptr_cast(
                        Operand::Move(Place::from(raw)),
                        Ty::unsigned_ty(UintTy::U8),
                        Mutability::Not,
                        source,
                        position,
                    );
                    let args = vec![
                        Operand::Move(Place::from(ptr)),
                        Operand::Constant(ConstOperand {
                            span,
                            user_ty: None,
                            const_: MirConst::try_from_uint(size as u128, UintTy::Usize).unwrap(),
                        }),
                        Operand::Constant(ConstOperand {
                            span,
                            user_ty: None,
                            const_: MirConst::from_bool(is_write),
                        }),
                    ];
                    let ret = unit_place(body, span);
                    body.insert_call(&root_object, source, position, args, ret);
                }
            }
            Action::LoopEntry { snapshot } => {
                let model = self.model(KaniModel::AliasingLoopEntry, vec![]);
                let ptr = body.insert_assignment(
                    Rvalue::AddressOf(RawPtrKind::Mut, Place::from(snapshot)),
                    source,
                    position,
                );
                let ret = unit_place(body, span);
                body.insert_call(
                    &model,
                    source,
                    position,
                    vec![Operand::Move(Place::from(ptr))],
                    ret,
                );
            }
            Action::LoopHead { snapshot, common, outer } => {
                let model = self.model(KaniModel::AliasingLoopHead, vec![]);
                let ptr = body.insert_assignment(
                    Rvalue::AddressOf(RawPtrKind::Const, Place::from(snapshot)),
                    source,
                    position,
                );
                // The outer loop's mask of the tags accesses may be local to, or every tag.
                let outer_inits = match outer {
                    Some(outer) => Operand::Copy(Place {
                        local: outer,
                        projection: vec![ProjectionElem::Field(3, Ty::unsigned_ty(UintTy::U64))],
                    }),
                    None => Operand::Constant(ConstOperand {
                        span,
                        user_ty: None,
                        const_: MirConst::try_from_uint(u64::MAX as u128, UintTy::U64).unwrap(),
                    }),
                };
                body.insert_call(
                    &model,
                    source,
                    position,
                    vec![Operand::Move(Place::from(ptr)), outer_inits],
                    Place::from(common),
                );
            }
            Action::LoopUsable { snapshot, tag_local, is_write, check } => {
                let model = self.model(KaniModel::WatchedLoopUsable, vec![]);
                let ptr = body.insert_assignment(
                    Rvalue::AddressOf(RawPtrKind::Const, Place::from(snapshot)),
                    source,
                    position,
                );
                let code = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not);
                body.insert_call(
                    &model,
                    source,
                    position,
                    vec![
                        Operand::Move(Place::from(ptr)),
                        Operand::Copy(Place::from(tag_local)),
                        bool_operand(is_write, span),
                        bool_operand(check, span),
                    ],
                    Place::from(code),
                );
                if check {
                    self.insert_ub_check(
                        body,
                        code,
                        ACCESS_INVALIDATED,
                        MSG_INVALIDATED,
                        source,
                        position,
                    );
                    self.insert_ub_check(
                        body,
                        code,
                        ACCESS_PROTECTOR,
                        MSG_PROTECTOR,
                        source,
                        position,
                    );
                    if is_write {
                        self.insert_ub_check(
                            body,
                            code,
                            ACCESS_WRITE_FROZEN,
                            MSG_WRITE_FROZEN,
                            source,
                            position,
                        );
                    }
                }
            }
            Action::LoopLatch { snapshot, common } => {
                let model = self.model(KaniModel::AliasingLoopLatch, vec![]);
                let ptr = body.insert_assignment(
                    Rvalue::AddressOf(RawPtrKind::Const, Place::from(snapshot)),
                    source,
                    position,
                );
                let ok = body.new_local(Ty::bool_ty(), span, Mutability::Mut);
                let u64_ty = Ty::unsigned_ty(UintTy::U64);
                let field = |index| Place {
                    local: common,
                    projection: vec![ProjectionElem::Field(index, u64_ty)],
                };
                body.insert_call(
                    &model,
                    source,
                    position,
                    vec![
                        Operand::Move(Place::from(ptr)),
                        Operand::Copy(field(0)),
                        Operand::Copy(field(1)),
                        Operand::Copy(field(2)),
                        Operand::Copy(field(3)),
                    ],
                    Place::from(ok),
                );
                // With `poison`, a failed check makes the monitor answer `OK` from then on
                // (`watched_aliasing_loop_latch`) instead of stopping the execution.
                let check_type = if self.pass.watched && cost_opt("poison") {
                    &self.pass.check_type
                } else {
                    &self.pass.unknown_check_type
                };
                body.insert_check(check_type, source, position, Some(ok), MSG_LOOP_ROOTS);
            }
            Action::EndProtector { tag_local } => {
                let code = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not);
                let end = self.model(KaniModel::AliasingEndProtector, vec![]);
                let args = vec![Operand::Copy(Place::from(tag_local))];
                body.insert_call(&end, source, position, args, Place::from(code));
                self.insert_access_checks(body, code, true, source, position);
            }
            Action::EndInPlaceProtector { tag_local } => {
                let code = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not);
                let end = self.model(KaniModel::AliasingEndInPlaceProtector, vec![]);
                let args = vec![Operand::Copy(Place::from(tag_local))];
                body.insert_call(&end, source, position, args, Place::from(code));
                self.insert_access_checks(body, code, true, source, position);
            }
            Action::Unsupported { msg } => {
                body.insert_check(&self.pass.unsupported_check_type, source, position, None, &msg);
            }
            Action::ReplacedCall => {
                let skipped = body.new_local(Ty::bool_ty(), span, Mutability::Not);
                let replaced = self.model(KaniModel::AliasingReplacedCall, vec![]);
                body.insert_call(&replaced, source, position, vec![], Place::from(skipped));
                body.insert_check(
                    &self.pass.unknown_check_type,
                    source,
                    position,
                    Some(skipped),
                    MSG_REPLACED_CALL,
                );
            }
            Action::UnsupportedIf { guard, msg } => {
                let span = source.span(body.blocks());
                let enabled = self.guard_operand(body, &guard, source, position);
                let supported = body.insert_binary_op(
                    BinOp::Eq,
                    enabled,
                    bool_operand(false, span),
                    source,
                    position,
                );
                body.insert_check(
                    &self.pass.unknown_check_type,
                    source,
                    position,
                    Some(supported),
                    &msg,
                );
            }
            Action::SetTag { tag_local, value } => {
                let operand = self.tag_operand(body, value, source, position);
                body.assign_to(
                    Place::from(tag_local),
                    Rvalue::Use(operand, rustc_public::mir::WithRetag::No),
                    source,
                    position,
                );
            }
            Action::SetTags { assignments } => {
                // Read every value into a temporary first: the sources may be among the targets.
                let temps: Vec<_> = assignments
                    .iter()
                    .map(|(_, value)| {
                        let operand = self.tag_operand(body, value.clone(), source, position);
                        body.insert_assignment(
                            Rvalue::Use(operand, rustc_public::mir::WithRetag::No),
                            source,
                            position,
                        )
                    })
                    .collect();
                for ((tag_local, _), temp) in assignments.iter().zip(temps) {
                    body.assign_to(
                        Place::from(*tag_local),
                        Rvalue::Use(
                            Operand::Copy(Place::from(temp)),
                            rustc_public::mir::WithRetag::No,
                        ),
                        source,
                        position,
                    );
                }
            }
            Action::NewBorrow {
                tag_local,
                place,
                parent,
                cells: cells @ (Cells::Runs(_) | Cells::Dyn),
                is_shared,
                is_protected,
                is_strong,
                guard,
            } => {
                // The referent's cells are found here: whether the tracked byte is in one, from
                // its index in the referent. A trait object whose vtable does not tell gets the
                // unknown tag, without a retag (the read before it fails where it covers the
                // tracked byte: `ReadOutsideCells`).
                let ty = place.ty(body.locals()).unwrap();
                let enabled = self.guard_operand(body, &guard, source, position);
                let ptr = self.address_of(body, place, source, position);
                let (cell_here, known) =
                    self.cell_here(body, &cells, &enabled, ptr, ty, source, position);
                let enabled = self.and_known(body, enabled, known, source, position);
                let new_borrow = self.model(KaniModel::AliasingNewBorrowCell, vec![ty]);
                let mut args = vec![
                    enabled,
                    self.tag_operand(body, parent.clone(), source, position),
                    Operand::Move(Place::from(ptr)),
                    Operand::Copy(Place::from(cell_here)),
                    bool_operand(self.is_freeze(ty), span),
                    bool_operand(is_shared, span),
                    bool_operand(is_protected, span),
                    bool_operand(is_strong, span),
                ];
                self.push_wild_hint(&mut args, &parent, span);
                body.insert_call(&new_borrow, source, position, args, Place::from(tag_local));
                if is_protected && !self.pass.watched {
                    self.insert_decided_check(
                        body,
                        tag_local,
                        UNMODELED_TAG,
                        MSG_UNMODELED_PROTECTOR,
                        true,
                        source,
                        position,
                    );
                }
            }
            Action::NewBorrow {
                tag_local,
                place,
                parent,
                cells: Cells::Mask(cell_mask),
                is_shared,
                is_protected,
                is_strong,
                guard,
            } => {
                let ty = place.ty(body.locals()).unwrap();
                let model = if self.is_sized(ty) {
                    KaniModel::AliasingNewBorrow
                } else {
                    KaniModel::AliasingNewBorrowUnsized
                };
                let enabled = self.guard_operand(body, &guard, source, position);
                let ptr = self.address_of(body, place, source, position);
                let new_borrow = self.model(model, vec![ty]);
                let mut args = vec![
                    enabled,
                    self.tag_operand(body, parent.clone(), source, position),
                    Operand::Move(Place::from(ptr)),
                ];
                if model == KaniModel::AliasingNewBorrow {
                    args.push(body.new_uint_operand(cell_mask as u128, UintTy::U64, span));
                }
                args.push(bool_operand(self.is_freeze(ty), span));
                args.push(bool_operand(is_shared, span));
                args.push(bool_operand(is_protected, span));
                args.push(bool_operand(is_strong, span));
                self.push_wild_hint(&mut args, &parent, span);
                body.insert_call(&new_borrow, source, position, args, Place::from(tag_local));
                // The watched-tag monitor has no bound on tags: it never returns `UNMODELED_TAG`.
                if is_protected && !self.pass.watched {
                    // Out of tags, a protector that applies at the tracked byte is unsupported;
                    // the check's assumption keeps `UNMODELED_TAG` out of every tag local.
                    self.insert_decided_check(
                        body,
                        tag_local,
                        UNMODELED_TAG,
                        MSG_UNMODELED_PROTECTOR,
                        true,
                        source,
                        position,
                    );
                }
            }
            Action::UnmodeledRetag { place, guard } => {
                // An access through the unknown tag, which changes nothing: its result is
                // `ACCESS_UNKNOWN_TAG` exactly when the reference covers the tracked byte. The
                // execution goes on as if the reference had not been created, as it did before
                // this check: the reference has the unknown tag, so accesses through it fail too.
                let ty = place.ty(body.locals()).unwrap();
                let model = if self.is_sized(ty) {
                    KaniModel::AliasingAccess
                } else {
                    KaniModel::AliasingAccessUnsized
                };
                let enabled = self.guard_operand(body, &guard, source, position);
                let ptr = self.address_of(body, place, source, position);
                let code = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not);
                let access = self.model(model, vec![ty]);
                // With `poison` (watched-tag monitor), the tag `UNMODELED_TAG`, which that monitor
                // never produces and treats as an unknown tag: it tells the wrapper that this
                // "cannot check" result does not stop the execution, so it must not make the
                // monitor answer `OK` afterwards (`watched_aliasing_access_bytes`).
                // This site checks `ACCESS_UNKNOWN_TAG` only. In a footprint proof's harness,
                // after the call of the proof's target touched the tracked byte, the access returns
                // `ACCESS_UNKNOWN_FOOTPRINT_POST` instead, which the watched-tag monitor's pruning
                // counts as reported (`wpoison!`): the run's later reports are dropped with no
                // check failed here. That hides nothing: there every later event at the tracked
                // byte returns the same result and fails closed.
                let tag = if self.pass.watched && cost_opt("poison") {
                    UNMODELED_TAG
                } else {
                    UNKNOWN_TAG
                };
                let mut args = vec![
                    enabled,
                    body.new_uint_operand(tag as u128, UintTy::U8, span),
                    Operand::Move(Place::from(ptr)),
                    bool_operand(false, span),
                ];
                self.push_wild_hint(&mut args, &TagValue::Const(UNKNOWN_TAG), span);
                body.insert_call(&access, source, position, args, Place::from(code));
                self.insert_decided_check(
                    body,
                    code,
                    ACCESS_UNKNOWN_TAG,
                    MSG_UNMODELED_CELLS,
                    false,
                    source,
                    position,
                );
            }
            Action::ReadOutsideCells {
                place,
                tag,
                cells: cells @ (Cells::Runs(_) | Cells::Dyn),
                guard,
            } => {
                let ty = place.ty(body.locals()).unwrap();
                let enabled = self.guard_operand(body, &guard, source, position);
                let ptr = self.address_of(body, place, source, position);
                let (cell_here, known) =
                    self.cell_here(body, &cells, &enabled, ptr, ty, source, position);
                if let Some(known) = known {
                    // A vtable that does not tell: as for a referent whose cells are unknown
                    // (`Action::UnmodeledRetag`), an access through the unknown tag, which changes
                    // nothing and fails as unsupported where the reference covers the tracked
                    // byte.
                    let unknown = body.insert_binary_op(
                        BinOp::Eq,
                        Operand::Copy(Place::from(known)),
                        bool_operand(false, span),
                        source,
                        position,
                    );
                    let unknown_enabled = body.insert_binary_op(
                        BinOp::BitAnd,
                        enabled.clone(),
                        Operand::Copy(Place::from(unknown)),
                        source,
                        position,
                    );
                    let code = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not);
                    let access = self.model(KaniModel::AliasingAccessUnsized, vec![ty]);
                    let tag = if self.pass.watched && cost_opt("poison") {
                        UNMODELED_TAG
                    } else {
                        UNKNOWN_TAG
                    };
                    let mut args = vec![
                        Operand::Copy(Place::from(unknown_enabled)),
                        body.new_uint_operand(tag as u128, UintTy::U8, span),
                        Operand::Copy(Place::from(ptr)),
                        bool_operand(false, span),
                    ];
                    self.push_wild_hint(&mut args, &TagValue::Const(UNKNOWN_TAG), span);
                    body.insert_call(&access, source, position, args, Place::from(code));
                    self.insert_decided_check(
                        body,
                        code,
                        ACCESS_UNKNOWN_TAG,
                        MSG_UNMODELED_CELLS,
                        false,
                        source,
                        position,
                    );
                }
                let enabled = self.and_known(body, enabled, known, source, position);
                let code = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not);
                let read = self.model(KaniModel::AliasingReadOutsideCell, vec![ty]);
                let mut args = vec![
                    enabled,
                    self.tag_operand(body, tag.clone(), source, position),
                    Operand::Move(Place::from(ptr)),
                    Operand::Copy(Place::from(cell_here)),
                ];
                self.push_wild_hint(&mut args, &tag, span);
                body.insert_call(&read, source, position, args, Place::from(code));
                self.insert_access_checks(body, code, false, source, position);
            }
            Action::ReadOutsideCells { place, tag, cells: Cells::Mask(cell_mask), guard } => {
                let ty = place.ty(body.locals()).unwrap();
                let enabled = self.guard_operand(body, &guard, source, position);
                let ptr = self.address_of(body, place, source, position);
                let code = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not);
                let read = self.model(KaniModel::AliasingReadOutsideCells, vec![ty]);
                let mut args = vec![
                    enabled,
                    self.tag_operand(body, tag.clone(), source, position),
                    Operand::Move(Place::from(ptr)),
                    body.new_uint_operand(cell_mask as u128, UintTy::U64, span),
                ];
                self.push_wild_hint(&mut args, &tag, span);
                body.insert_call(&read, source, position, args, Place::from(code));
                self.insert_access_checks(body, code, false, source, position);
            }
            Action::DropRetag { place, parent, callee } => {
                let tag_local = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not);
                self.insert(
                    body,
                    Action::NewBorrow {
                        tag_local,
                        place,
                        parent,
                        cells: Cells::Mask(0),
                        is_shared: false,
                        is_protected: false,
                        is_strong: true,
                        guard: vec![],
                    },
                    source,
                    position,
                );
                self.insert(
                    body,
                    Action::PushCall {
                        callee: CallKey::Id(callee),
                        tags: vec![TagValue::Local(tag_local)],
                    },
                    source,
                    position,
                );
            }
            Action::PushCall { callee, tags } => {
                let push = self.model(KaniModel::AliasingPushCall, vec![]);
                let (key, sig) = call_key_operands(body, &callee, span);
                let mut args = vec![key, sig];
                for index in 0..MAX_ARG_TAGS {
                    let tag = tags.get(index).cloned().unwrap_or(TagValue::Const(UNKNOWN_TAG));
                    args.push(self.tag_operand(body, tag, source, position));
                }
                let ret = unit_place(body, span);
                body.insert_call(&push, source, position, args, ret);
            }
            Action::RetFresh { fresh, tags } => {
                let frame_count = Operand::Copy(Place::from(self.frame_count.unwrap()));
                for (fresh, tag) in fresh.iter().zip(tags) {
                    let tag = self.tag_operand(body, tag, source, position);
                    let in_frame = body.insert_binary_op(
                        BinOp::Le,
                        frame_count.clone(),
                        tag.clone(),
                        source,
                        position,
                    );
                    let max = body.new_uint_operand(MAX_TAGS as u128, UintTy::U8, span);
                    let is_tag = body.insert_binary_op(BinOp::Lt, tag, max, source, position);
                    body.assign_to(
                        Place::from(*fresh),
                        Rvalue::BinaryOp(
                            BinOp::BitAnd,
                            Operand::Copy(Place::from(in_frame)),
                            Operand::Copy(Place::from(is_tag)),
                        ),
                        source,
                        position,
                    );
                }
            }
            Action::Return { tags, fresh } => {
                let ret_model = self.model(KaniModel::AliasingReturn, vec![]);
                // Without a frame count, the function created no tags: passing the unknown tag
                // as the count keeps them all.
                let frame_count = match self.frame_count {
                    Some(local) => Operand::Copy(Place::from(local)),
                    None => body.new_uint_operand(UNKNOWN_TAG as u128, UintTy::U8, span),
                };
                let own_addr = self.own_addr(body, source, position, span);
                let mut args = vec![
                    body.new_uint_operand(self.own_id as u128, UintTy::U64, span),
                    body.new_uint_operand(self.own_method as u128, UintTy::U64, span),
                    own_addr,
                    body.new_uint_operand(self.own_sig() as u128, UintTy::U64, span),
                    frame_count,
                ];
                for index in 0..MAX_RET_TAGS {
                    let tag = tags.get(index).cloned().unwrap_or(TagValue::Const(UNKNOWN_TAG));
                    args.push(self.tag_operand(body, tag, source, position));
                }
                // Without the edge computation, every returned tag may be one the function
                // created; a missing pointer has the unknown tag, which is not.
                for index in 0..MAX_RET_TAGS {
                    args.push(match fresh.get(index) {
                        Some(local) => Operand::Copy(Place::from(*local)),
                        None => bool_operand(index < tags.len(), span),
                    });
                }
                let ret = unit_place(body, span);
                body.insert_call(&ret_model, source, position, args, ret);
            }
            Action::FpItem {
                phase,
                ptr,
                pointee,
                tag,
                lo,
                hi,
                elem,
                unit,
                is_write,
                prot,
                cell_mask,
                freeze,
                psize,
                align,
                source: source_id,
                generated,
                static_source,
            } => {
                let raw_ty = Ty::new_ptr(pointee, Mutability::Not);
                let raw = body.insert_assignment(
                    Rvalue::Cast(CastKind::Transmute, Operand::Copy(ptr), raw_ty),
                    source,
                    position,
                );
                let as_copy = |op: Operand| match op {
                    Operand::Move(place) => Operand::Copy(place),
                    other => other,
                };
                let mut args = vec![
                    self.tag_operand(body, tag.clone(), source, position),
                    Operand::Move(Place::from(raw)),
                    as_copy(lo),
                    as_copy(hi),
                    body.new_uint_operand(elem as u128, UintTy::Usize, span),
                    body.new_uint_operand(unit as u128, UintTy::U8, span),
                    bool_operand(is_write, span),
                ];
                match phase {
                    0 => {
                        args.push(bool_operand(self.may_wild(&tag), span));
                        let model = self.model(KaniModel::WatchedFpSim, vec![pointee]);
                        let ret = unit_place(body, span);
                        body.insert_call(&model, source, position, args, ret);
                    }
                    1 => {
                        // The range inside its source's allocation (a failed safety check if
                        // not), and the extent check, which counts every range but those of a
                        // static source: the proof runs on the caller's own static, whose
                        // allocation is the same in both, while the extent check is about the
                        // allocations the proof's harness places the call's arguments in.
                        let extent = self.model(KaniModel::WatchedFpExtentItem, vec![pointee]);
                        let extent_args = vec![
                            Operand::Copy(Place::from(raw)),
                            args[2].clone(),
                            args[3].clone(),
                            body.new_uint_operand(elem as u128, UintTy::Usize, span),
                            body.new_uint_operand(unit as u128, UintTy::U8, span),
                            body.new_uint_operand(psize as u128, UintTy::Usize, span),
                            body.new_uint_operand(align as u128, UintTy::Usize, span),
                            bool_operand(!static_source, span),
                        ];
                        let ret = unit_place(body, span);
                        body.insert_call(&extent, source, position, extent_args, ret);
                        args.push(body.new_uint_operand(prot as u128, UintTy::U8, span));
                        args.push(body.new_uint_operand(cell_mask as u128, UintTy::U64, span));
                        args.push(bool_operand(freeze, span));
                        args.push(body.new_uint_operand(psize as u128, UintTy::Usize, span));
                        args.push(body.new_uint_operand(align as u128, UintTy::Usize, span));
                        args.push(body.new_uint_operand(source_id as u128, UintTy::U8, span));
                        args.push(bool_operand(generated, span));
                        let model = self.model(KaniModel::WatchedFpPlace, vec![pointee]);
                        let ret = unit_place(body, span);
                        body.insert_call(&model, source, position, args, ret);
                    }
                    _ => {
                        args.push(bool_operand(self.may_wild(&tag), span));
                        let model = self.model(KaniModel::WatchedFpEvent, vec![pointee]);
                        let code =
                            body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not);
                        body.insert_call(&model, source, position, args, Place::from(code));
                        // `frees` (unit 4) is a deallocation: a write, and the protector check.
                        let free = unit == 4;
                        // The stub's own access: its reports carry the item's label, which names
                        // it by its text in the footprint (where the item's call has its span).
                        let label = self.fp_replay_label(span, unit, is_write);
                        let label = alarm_labels_enabled().then_some(label.as_str());
                        self.insert_access_checks_labeled(
                            body,
                            code,
                            is_write || free,
                            label,
                            source,
                            position,
                        );
                        if free {
                            self.insert_ub_check_labeled(
                                body,
                                code,
                                ACCESS_PROTECTED_DEALLOC,
                                MSG_DEALLOC_PROTECTED,
                                label,
                                source,
                                position,
                            );
                        }
                    }
                }
            }
            Action::FpKeepSrc { tag, keep } => {
                let tag = self.tag_operand(body, tag, source, position);
                let model = self.model(KaniModel::WatchedFpKeepSrc, vec![]);
                let ret = unit_place(body, span);
                let args = vec![tag, body.new_uint_operand(keep as u128, UintTy::U8, span)];
                body.insert_call(&model, source, position, args, ret);
            }
            Action::FpKeepWhere { ptr, pointee, lo, hi, elem, unit, perm, keep, stub } => {
                let raw_ty = Ty::new_ptr(pointee, Mutability::Not);
                let raw = body.insert_assignment(
                    Rvalue::Cast(CastKind::Transmute, Operand::Copy(ptr), raw_ty),
                    source,
                    position,
                );
                let as_copy = |op: Operand| match op {
                    Operand::Move(place) => Operand::Copy(place),
                    other => other,
                };
                let args = vec![
                    Operand::Move(Place::from(raw)),
                    as_copy(lo),
                    as_copy(hi),
                    body.new_uint_operand(elem as u128, UintTy::Usize, span),
                    body.new_uint_operand(unit as u128, UintTy::U8, span),
                    body.new_uint_operand(perm as u128, UintTy::U8, span),
                    body.new_uint_operand(keep as u128, UintTy::U8, span),
                    bool_operand(stub, span),
                ];
                let model = self.model(KaniModel::WatchedFpKeepWhere, vec![pointee]);
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, args, ret);
            }
            Action::FpKept { tag, ptr, pointee, keep, kind, perm, cell_mask, freeze, other } => {
                let raw_ty = Ty::new_ptr(pointee, Mutability::Not);
                let raw = body.insert_assignment(
                    Rvalue::Cast(CastKind::Transmute, Operand::Copy(ptr), raw_ty),
                    source,
                    position,
                );
                let args = vec![
                    self.tag_operand(body, tag, source, position),
                    Operand::Move(Place::from(raw)),
                    body.new_uint_operand(keep as u128, UintTy::U8, span),
                    body.new_uint_operand(kind as u128, UintTy::U8, span),
                    body.new_uint_operand(perm as u128, UintTy::U8, span),
                    body.new_uint_operand(cell_mask as u128, UintTy::U64, span),
                    bool_operand(freeze, span),
                    body.new_uint_operand(other as u128, UintTy::U8, span),
                ];
                let model = self.model(KaniModel::WatchedFpKept, vec![pointee]);
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, args, ret);
            }
            Action::FpKeep { src, ptr, pointee, keep, kind, perm, cell_mask, freeze, other } => {
                let raw_ty = Ty::new_ptr(pointee, Mutability::Not);
                let raw = body.insert_assignment(
                    Rvalue::Cast(CastKind::Transmute, Operand::Copy(ptr.clone()), raw_ty),
                    source,
                    position,
                );
                let args = vec![
                    self.tag_operand(body, src, source, position),
                    Operand::Move(Place::from(raw)),
                    body.new_uint_operand(keep as u128, UintTy::U8, span),
                    body.new_uint_operand(kind as u128, UintTy::U8, span),
                    body.new_uint_operand(perm as u128, UintTy::U8, span),
                    body.new_uint_operand(cell_mask as u128, UintTy::U64, span),
                    bool_operand(freeze, span),
                    body.new_uint_operand(other as u128, UintTy::U8, span),
                ];
                let model = self.model(KaniModel::WatchedFpKeep, vec![pointee]);
                let tag = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not);
                body.insert_call(&model, source, position, args, Place::from(tag));
                // The kept pointer is in memory (the stub's result, whose address the keep
                // takes, or a stored place): its tag goes to shadow memory, and the ungated
                // mode's escape bit sees it.
                if self.pass.footprints_ungated {
                    self.insert(
                        body,
                        Action::FpEscapeKeep { place: ptr.clone() },
                        source,
                        position,
                    );
                }
                self.insert(
                    body,
                    Action::StoreTag {
                        place: ptr,
                        tag: TagValue::Local(tag),
                        guard: vec![],
                        outlives_frame: true,
                    },
                    source,
                    position,
                );
            }
            Action::FpStubStart => {
                // The stub's start, at its entry, before anything its clauses do: a precondition, a
                // `panics_if` or the remembers of `old` that panic or assume would otherwise end an
                // execution before the stub's checks, also when the stub is reached through a
                // function pointer, without the covers of a direct call.
                let stub = self.fp.stub.clone().unwrap_or_default();
                // The cover that, with the one at the stub's return (after its postconditions,
                // `terminator_actions`), detects a stub that cuts every execution, also when it is
                // reached through a function pointer (`Action::FpCover`).
                self.insert(
                    body,
                    Action::FpCover {
                        returned: false,
                        site: format!("inside the stub `{}`", self.name),
                    },
                    source,
                    position,
                );
                // The instantiation the stub replaces, for the record of the ungated mode, which
                // asks for a proof that covers it.
                self.insert_cover(
                    body,
                    bool_operand(true, span),
                    &format!("{}{}", kani_metadata::FOOTPRINT_STUB_COVER_PREFIX, stub.instance_id),
                    source,
                    position,
                );
                // A stub that cannot be relied on fails closed, and stops, unless a specification
                // is evaluated (as `ReplacedCall`). The stub of an inner call of the recursive
                // function the unit proves, the induction hypothesis: only at an inner call (by
                // depth), and only if its value havoc and clauses cannot cut the proof's
                // executions.
                if stub.recursion {
                    let depth = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not);
                    let model = self.model(KaniModel::WatchedFpDepth, vec![]);
                    body.insert_call(&model, source, position, vec![], Place::from(depth));
                    let one = body.new_uint_operand(1, UintTy::U8, span);
                    let inner = body.insert_binary_op(
                        BinOp::Gt,
                        Operand::Copy(Place::from(depth)),
                        one,
                        source,
                        position,
                    );
                    body.insert_check(
                        &self.pass.unknown_check_type,
                        source,
                        position,
                        Some(inner),
                        MSG_FP_RECURSION_DEPTH,
                    );
                }
                let unsupported =
                    if stub.recursion && !(stub.havoc_complete && !stub.clause_assumes) {
                        Some(MSG_FP_RECURSION_HAVOC)
                    } else if !stub.proved_instance {
                        Some(if stub.generic { MSG_FP_GENERIC } else { MSG_FP_UNPROVED })
                    } else {
                        None
                    };
                if let Some(msg) = unsupported {
                    let skipped = body.new_local(Ty::bool_ty(), span, Mutability::Not);
                    let replaced = self.model(KaniModel::AliasingReplacedCall, vec![]);
                    body.insert_call(&replaced, source, position, vec![], Place::from(skipped));
                    body.insert_check(
                        &self.pass.unknown_check_type,
                        source,
                        position,
                        Some(skipped),
                        msg,
                    );
                }
                // Where the stub can never pass its gate (the gated mode, or a unit where a panic
                // may end an execution without a failure, `panic_not_failure`), the gate fails here
                // as well, where the stub starts, before its clauses: one that panics or assumes
                // would end the execution before the gate, and a caller that expects or permits a
                // panic would pass where the function's body has undefined behavior.
                if !self.pass.footprints_ungated || self.pass.panic_not_failure.is_some() {
                    let never = body.new_local(Ty::bool_ty(), span, Mutability::Not);
                    let replaced = self.model(KaniModel::AliasingReplacedCall, vec![]);
                    body.insert_call(&replaced, source, position, vec![], Place::from(never));
                    body.insert_check(
                        &self.pass.footprint_gate,
                        source,
                        position,
                        Some(never),
                        if self.pass.footprints_ungated {
                            MSG_FP_GATE_UNGATED
                        } else {
                            MSG_FP_GATE
                        },
                    );
                }
                // The label of the reports after the stub, which its start records.
                let label_model = self.model(KaniModel::WatchedFpAlarmStub, vec![]);
                let label = self.fp.stub.as_ref().map_or(2, |stub| stub.alarm_label);
                let label = body.new_uint_operand(label as u128, UintTy::U8, span);
                let ret = unit_place(body, span);
                body.insert_call(&label_model, source, position, vec![label], ret);
                let model = self.model(KaniModel::WatchedFpStubBegin, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, vec![], ret);
            }
            Action::FpMark { phase } => {
                let stub = self.fp.stub.clone().unwrap_or_default();
                match phase {
                    0 | 1 => {
                        let model = if phase == 0 {
                            KaniModel::WatchedFpBegin
                        } else {
                            KaniModel::WatchedFpSimEnd
                        };
                        let model = self.model(model, vec![]);
                        let ret = unit_place(body, span);
                        body.insert_call(&model, source, position, vec![], ret);
                    }
                    2 => {
                        if let Some(local) = self.fp_end_ran {
                            self.insert(
                                body,
                                Action::FpSetFlag { local, value: true },
                                source,
                                position,
                            );
                        }
                        let model = self.model(KaniModel::WatchedFpCheck, vec![]);
                        let ok = body.new_local(Ty::bool_ty(), span, Mutability::Not);
                        body.insert_call(&model, source, position, vec![], Place::from(ok));
                        body.insert_check(
                            &self.pass.check_type,
                            source,
                            position,
                            Some(ok),
                            MSG_FP_REFINEMENT,
                        );
                        // Where the end check ran (a top-level call, outside specification
                        // mode): the cover that some execution of the proof's harness must
                        // satisfy, or the proof checked no footprint
                        // (`kani_metadata::FOOTPRINT_PROOF_CHECK_COVER`).
                        let model = self.model(KaniModel::WatchedFpCheckRuns, vec![]);
                        let runs = body.new_local(Ty::bool_ty(), span, Mutability::Not);
                        body.insert_call(&model, source, position, vec![], Place::from(runs));
                        self.insert_cover(
                            body,
                            Operand::Copy(Place::from(runs)),
                            kani_metadata::FOOTPRINT_PROOF_CHECK_COVER,
                            source,
                            position,
                        );
                    }
                    3 => {
                        // The stub's start, which `AliasingPass::transform` inserts at the stub's
                        // entry instead (`Action::FpStubStart`): before anything its clauses do,
                        // whatever the order of the contract's attributes.
                    }
                    4 => {
                        let model = self.model(KaniModel::WatchedFpPlaceEnd, vec![]);
                        let ok = body.new_local(Ty::bool_ty(), span, Mutability::Not);
                        let window =
                            body.new_uint_operand(stub.window as u128, UintTy::Usize, span);
                        body.insert_call(&model, source, position, vec![window], Place::from(ok));
                        body.insert_check(
                            &self.pass.unknown_check_type,
                            source,
                            position,
                            Some(ok),
                            MSG_FP_PLACEMENT,
                        );
                        // The extent check ends with the footprint's items, before the gate.
                        let model = self.model(KaniModel::WatchedFpExtentEnd, vec![]);
                        let window =
                            body.new_uint_operand(stub.window as u128, UintTy::Usize, span);
                        let ret = unit_place(body, span);
                        body.insert_call(&model, source, position, vec![window], ret);
                    }
                    7 => {
                        let model = self.model(KaniModel::WatchedFpKeepsBegin, vec![]);
                        let ret = unit_place(body, span);
                        body.insert_call(&model, source, position, vec![], ret);
                    }
                    13 => {
                        if let Some(local) = self.fp_keeps_ran {
                            self.insert(
                                body,
                                Action::FpSetFlag { local, value: true },
                                source,
                                position,
                            );
                        }
                        let model = self.model(KaniModel::WatchedFpKeepsDone, vec![]);
                        let ret = unit_place(body, span);
                        body.insert_call(&model, source, position, vec![], ret);
                    }
                    // The start of the proof's computation of the kept pointers' addresses: only
                    // the walk of the footprint's clauses reads it (`footprint_clause_regions`).
                    9 => {}
                    8 => {
                        // The keeps' end checks (`watched_fp_keep_check`), for every keep number
                        // (the model skips those the footprint does not have).
                        for keep in 0..FP_MAX_KEEPS {
                            let model = self.model(KaniModel::WatchedFpKeepCheck, vec![]);
                            let ret = unit_place(body, span);
                            let args = vec![body.new_uint_operand(keep as u128, UintTy::U8, span)];
                            body.insert_call(&model, source, position, args, ret);
                        }
                        let model = self.model(KaniModel::WatchedFpKeepsEnd, vec![]);
                        let ok = body.new_local(Ty::bool_ty(), span, Mutability::Not);
                        body.insert_call(&model, source, position, vec![], Place::from(ok));
                        body.insert_check(
                            &self.pass.check_type,
                            source,
                            position,
                            Some(ok),
                            MSG_FP_KEEP,
                        );
                    }
                    _ => {
                        if let Some(local) = self.fp_gate_ran {
                            self.insert(
                                body,
                                Action::FpSetFlag { local, value: true },
                                source,
                                position,
                            );
                        }
                        // Items of the lifted classes (static sources, `frees` items, keeps) in a
                        // function with a loop with a contract, a `kani::alias` predicate or
                        // recursion, in its body or a function it calls: no stub theorem covers
                        // them together, so the stub keeps its gate whatever its other conditions,
                        // with a check of its own (`fp_combination`).
                        let combined = fp_combination(&stub);
                        if self.pass.footprints_ungated && combined != 0 {
                            let never = body.insert_assignment(
                                Rvalue::Use(
                                    bool_operand(false, span),
                                    rustc_public::mir::WithRetag::No,
                                ),
                                source,
                                position,
                            );
                            body.insert_check(
                                &self.pass.footprint_gate,
                                source,
                                position,
                                Some(never),
                                &fp_combined_gate_msg(stub.lifted_kinds, combined),
                            );
                        }
                        // Phase 5, or `FP_MARK_GATE_EXCLUDED` with its reasons. The gate, and the
                        // conditional check of a stub whose proof used `#[kani::stub]`: failing
                        // checks of their own class that do not stop the execution, except while a
                        // specification is evaluated, where nothing the stub does is an event. In
                        // the ungated mode, the gate check passes where the call's placement is one
                        // the footprint's proof covered (`Action::FpArgsEnd`), but never for a
                        // footprint on the ungated mode's exclusion list (any other phase;
                        // `FP_EXCLUSIONS` names the reasons in the message), which the stub
                        // soundness proof does not cover, and only where the stub's value havocs
                        // can produce every value: otherwise its postcondition may cut the
                        // executions that reach the call (the stub soundness proof requires that it
                        // cuts none), and the caller sees fewer values than the body can return.
                        // And only where its clauses cannot assume: a `kani::assume` in a
                        // precondition or a postcondition cuts the caller's executions too.
                        // Nor with initialization checks: a caller may leave uninitialized bytes
                        // in an input that the proof's harness initialized.
                        let ungated = self.pass.footprints_ungated
                            && self.pass.panic_not_failure.is_none()
                            && !self.pass.value_checks.uninit
                            && phase == 5
                            && stub.havoc_complete
                            && !stub.clause_assumes
                            && !stub.owner_recursive;
                        let gate_ok = body.new_local(Ty::bool_ty(), span, Mutability::Not);
                        let model = self.model(KaniModel::WatchedFpGateOk, vec![]);
                        body.insert_call(
                            &model,
                            source,
                            position,
                            vec![bool_operand(ungated, span)],
                            Place::from(gate_ok),
                        );
                        let marked = if phase & FP_MARK_GATE_EXCLUDED != 0 {
                            u16::from(phase & !FP_MARK_GATE_EXCLUDED)
                        } else {
                            0
                        };
                        let excluded =
                            marked | if stub.owner_recursive { FP_EXCLUDE_RECURSIVE } else { 0 };
                        let msg = if self.pass.footprints_ungated && excluded != 0 {
                            fp_excluded_gate_msg(excluded)
                        } else if self.pass.footprints_ungated {
                            MSG_FP_GATE_UNGATED.to_string()
                        } else {
                            MSG_FP_GATE.to_string()
                        };
                        body.insert_check(
                            &self.pass.footprint_gate,
                            source,
                            position,
                            Some(gate_ok),
                            &msg,
                        );
                        // Where the gate may pass: its check of globals, with a message of its own
                        // (`watched_fp_gate_global_ok`).
                        if ungated {
                            let global_ok = body.new_local(Ty::bool_ty(), span, Mutability::Not);
                            let model = self.model(KaniModel::WatchedFpGateGlobalOk, vec![]);
                            body.insert_call(
                                &model,
                                source,
                                position,
                                vec![],
                                Place::from(global_ok),
                            );
                            body.insert_check(
                                &self.pass.footprint_gate,
                                source,
                                position,
                                Some(global_ok),
                                MSG_FP_GATE_GLOBAL,
                            );
                            // And its check of the escape bit (`watched_fp_gate_escape_ok`).
                            let escape_ok = body.new_local(Ty::bool_ty(), span, Mutability::Not);
                            let model = self.model(KaniModel::WatchedFpGateEscapeOk, vec![]);
                            body.insert_call(
                                &model,
                                source,
                                position,
                                vec![],
                                Place::from(escape_ok),
                            );
                            body.insert_check(
                                &self.pass.footprint_gate,
                                source,
                                position,
                                Some(escape_ok),
                                MSG_FP_GATE_ESCAPED,
                            );
                        }
                        let checks: Vec<(&CheckType, &str)> = stub
                            .conditional
                            .then_some((&self.pass.footprint_conditional, MSG_FP_CONDITIONAL))
                            .into_iter()
                            .collect();
                        for (check_type, msg) in checks {
                            let in_spec = body.new_local(Ty::bool_ty(), span, Mutability::Not);
                            let replaced = self.model(KaniModel::AliasingReplacedCall, vec![]);
                            body.insert_call(
                                &replaced,
                                source,
                                position,
                                vec![],
                                Place::from(in_spec),
                            );
                            body.insert_check(check_type, source, position, Some(in_spec), msg);
                        }
                    }
                }
            }
            Action::FpIndirect { drop } => {
                let model = self.model(KaniModel::WatchedFpIndirect, vec![]);
                let ok = body.new_local(Ty::bool_ty(), span, Mutability::Not);
                body.insert_call(&model, source, position, vec![], Place::from(ok));
                body.insert_check(
                    &self.pass.unknown_check_type,
                    source,
                    position,
                    Some(ok),
                    if drop { MSG_FP_INDIRECT_DROP } else { MSG_FP_INDIRECT },
                );
            }
            Action::FpAlloc { ptr, size } => {
                let ptr =
                    self.raw_ptr_operand(body, ptr, Ty::unsigned_ty(UintTy::U8), source, position);
                let model = self.model(KaniModel::WatchedFpAlloc, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, vec![ptr, size], ret);
            }
            Action::FpCover { returned, site } => {
                let prefix = if returned {
                    kani_metadata::FOOTPRINT_RETURN_COVER_PREFIX
                } else {
                    kani_metadata::FOOTPRINT_CALL_COVER_PREFIX
                };
                self.insert_cover(
                    body,
                    bool_operand(true, span),
                    &format!("{prefix}{site}"),
                    source,
                    position,
                );
            }
            Action::FpArgsBegin => {
                let model = self.model(KaniModel::WatchedFpArgsBegin, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, vec![], ret);
                // And the extent check, which counts the same pointers (`Action::FpArg`).
                let model = self.model(KaniModel::WatchedFpExtentBegin, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, vec![], ret);
            }
            Action::FpArg { tag, ptr, generated, align } => {
                let Some(ptr) = ptr else {
                    let model = self.model(KaniModel::WatchedFpArgUnknown, vec![]);
                    let ret = unit_place(body, span);
                    body.insert_call(&model, source, position, vec![], ret);
                    return;
                };
                let ptr_ty = ptr.ty(body.locals()).unwrap();
                let pointee = ptr_ty.kind().builtin_deref(true).unwrap().ty;
                let ptr = self.raw_ptr_operand(body, Operand::Copy(ptr), pointee, source, position);
                let ptr_copy = match &ptr {
                    Operand::Move(place) => Operand::Copy(place.clone()),
                    other => other.clone(),
                };
                let tag = self.tag_operand(body, tag, source, position);
                let model = self.model(KaniModel::WatchedFpArg, vec![pointee]);
                let args = vec![
                    tag,
                    ptr,
                    bool_operand(generated, span),
                    body.new_uint_operand(align as u128, UintTy::Usize, span),
                ];
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, args, ret);
                // The extent check counts every pointer the placement check does.
                let model = self.model(KaniModel::WatchedFpExtentArg, vec![pointee]);
                let args = vec![
                    ptr_copy,
                    bool_operand(generated, span),
                    body.new_uint_operand(align as u128, UintTy::Usize, span),
                ];
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, args, ret);
            }
            Action::FpArgValid { ptr } => {
                let ptr_ty = ptr.ty(body.locals()).unwrap();
                let pointee = ptr_ty.kind().builtin_deref(true).unwrap().ty;
                let ptr = self.raw_ptr_operand(body, Operand::Copy(ptr), pointee, source, position);
                let model = self.model(KaniModel::WatchedFpArgValid, vec![pointee]);
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, vec![ptr], ret);
            }
            Action::FpRangeUnknown => {
                let model = self.model(KaniModel::WatchedFpRangeUnknown, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, vec![], ret);
            }
            Action::FpArgValueValid { local } => {
                let ty = body.locals()[local].ty;
                let raw = body.insert_assignment(
                    Rvalue::AddressOf(RawPtrKind::Const, Place::from(local)),
                    source,
                    position,
                );
                let model = self.model(KaniModel::WatchedFpArgValid, vec![ty]);
                let ret = unit_place(body, span);
                body.insert_call(
                    &model,
                    source,
                    position,
                    vec![Operand::Move(Place::from(raw))],
                    ret,
                );
            }
            Action::FpArgLenValid { ptr, elem } => {
                let len = body.insert_assignment(
                    Rvalue::UnaryOp(UnOp::PtrMetadata, Operand::Copy(ptr)),
                    source,
                    position,
                );
                let model = self.model(KaniModel::WatchedFpLenValid, vec![]);
                let ret = unit_place(body, span);
                let elem = body.new_uint_operand(elem as u128, UintTy::Usize, span);
                body.insert_call(
                    &model,
                    source,
                    position,
                    vec![Operand::Move(Place::from(len)), elem],
                    ret,
                );
            }
            Action::FpResultValid => {
                let ty = body.locals()[0].ty;
                let raw = body.insert_assignment(
                    Rvalue::AddressOf(RawPtrKind::Const, Place::from(0)),
                    source,
                    position,
                );
                let model = self.model(KaniModel::WatchedFpResultValid, vec![ty]);
                let ret = unit_place(body, span);
                body.insert_call(
                    &model,
                    source,
                    position,
                    vec![Operand::Move(Place::from(raw))],
                    ret,
                );
            }
            Action::FpRangeValid { ptr, pointee, elem_ty, lo, hi, unit } => {
                // The source as a raw pointer to its elements (the data pointer of a slice).
                let raw = body.insert_assignment(
                    Rvalue::Cast(
                        CastKind::Transmute,
                        Operand::Copy(ptr),
                        Ty::new_ptr(pointee, Mutability::Not),
                    ),
                    source,
                    position,
                );
                let base = body.insert_ptr_cast(
                    Operand::Move(Place::from(raw)),
                    elem_ty,
                    Mutability::Not,
                    source,
                    position,
                );
                let as_copy = |op: Operand| match op {
                    Operand::Move(place) => Operand::Copy(place),
                    other => other,
                };
                let args = vec![
                    Operand::Move(Place::from(base)),
                    as_copy(lo),
                    as_copy(hi),
                    body.new_uint_operand(unit as u128, UintTy::U8, span),
                ];
                let model = self.model(KaniModel::WatchedFpRangeValid, vec![elem_ty]);
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, args, ret);
            }
            Action::FpArgsEnd { window } => {
                let model = self.model(KaniModel::WatchedFpArgsEnd, vec![]);
                let size = body.new_uint_operand(window as u128, UintTy::Usize, span);
                let generated = body.new_local(Ty::bool_ty(), span, Mutability::Not);
                body.insert_call(&model, source, position, vec![size], Place::from(generated));
                // Where only the generated proof covers the placement (the generated-placement
                // case), the record of the ungated mode asks for that proof: one that verified, of
                // at least this size, and that returned from a call of this instantiation.
                if window != 0 {
                    let id = self.instance_id.clone();
                    self.insert_cover(
                        body,
                        Operand::Copy(Place::from(generated)),
                        &format!(
                            "{}{window}{}{id}",
                            kani_metadata::FOOTPRINT_STUB_GENERATED_COVER_PREFIX,
                            kani_metadata::FOOTPRINT_GENERATED_COVER_BYTES,
                        ),
                        source,
                        position,
                    );
                }
            }
            Action::FpAllocLocal { local, size } => {
                let ptr = self.byte_address(body, Place::from(local), source, position);
                let size = body.new_uint_operand(size as u128, UintTy::Usize, span);
                let model = self.model(KaniModel::WatchedFpAlloc, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, vec![ptr, size], ret);
            }
            Action::FpAssume { on } => {
                let status = Operand::Copy(Place::from(self.fp_status.unwrap()));
                let model = self.model(KaniModel::WatchedFpAssume, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(
                    &model,
                    source,
                    position,
                    vec![status, bool_operand(on, span)],
                    ret,
                );
            }
            Action::FpSepBegin => {
                let model = self.model(KaniModel::WatchedFpSepBegin, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, vec![], ret);
            }
            Action::FpSep { ptr } => {
                let ret = unit_place(body, span);
                let Some(ptr) = ptr else {
                    let model = self.model(KaniModel::WatchedFpSepUnknown, vec![]);
                    body.insert_call(&model, source, position, vec![], ret);
                    return;
                };
                let ptr_ty = ptr.ty(body.locals()).unwrap();
                let pointee = ptr_ty.kind().builtin_deref(true).unwrap().ty;
                let ptr = self.raw_ptr_operand(body, Operand::Copy(ptr), pointee, source, position);
                let model = self.model(KaniModel::WatchedFpSep, vec![pointee]);
                body.insert_call(&model, source, position, vec![ptr], ret);
            }
            Action::FpSepEnd => {
                // Kept in a local of this call: inner calls overwrite the static's fields, and
                // the cover is at the return (`Action::FpProofReturned`).
                let status = Operand::Copy(Place::from(self.fp_status.unwrap()));
                let model = self.model(KaniModel::WatchedFpSepEnd, vec![]);
                body.insert_call(
                    &model,
                    source,
                    position,
                    vec![status],
                    Place::from(self.fp_sep.unwrap()),
                );
                // And whether the call's pointers are all the harness's own.
                let model = self.model(KaniModel::WatchedFpSepOwn, vec![]);
                body.insert_call(
                    &model,
                    source,
                    position,
                    vec![],
                    Place::from(self.fp_sep_own.unwrap()),
                );
            }
            Action::FpProofReturned => {
                // Both covers at the return of the top-level call, which an execution reaches
                // only past the precondition's assumption, the body, the postconditions and the
                // end check; each names this instantiation, which the record of the ungated mode
                // asks for each instantiation a harness stubs.
                let status = Operand::Copy(Place::from(self.fp_status.unwrap()));
                let one = body.new_uint_operand(1, UintTy::U8, span);
                let top = body.insert_binary_op(BinOp::Eq, status, one, source, position);
                let id = self.instance_id.clone();
                self.insert_cover(
                    body,
                    Operand::Copy(Place::from(top)),
                    &format!("{}{id}", kani_metadata::FOOTPRINT_PROOF_RETURN_COVER_PREFIX),
                    source,
                    position,
                );
                let separate = body.insert_binary_op(
                    BinOp::BitAnd,
                    Operand::Copy(Place::from(top)),
                    Operand::Copy(Place::from(self.fp_sep.unwrap())),
                    source,
                    position,
                );
                // And each of those allocations started at its pointer and ended where the
                // pointee or the footprint's last range in it ended, as the snapshot saw them.
                let tight_model = self.model(KaniModel::WatchedFpSepTight, vec![]);
                let tight = body.new_local(Ty::bool_ty(), span, Mutability::Not);
                body.insert_call(&tight_model, source, position, vec![], Place::from(tight));
                let separate = body.insert_binary_op(
                    BinOp::BitAnd,
                    Operand::Copy(Place::from(separate)),
                    Operand::Copy(Place::from(tight)),
                    source,
                    position,
                );
                self.insert_cover(
                    body,
                    Operand::Copy(Place::from(separate)),
                    &format!("{}{id}", kani_metadata::FOOTPRINT_PROOF_SEPARATE_COVER_PREFIX),
                    source,
                    position,
                );
                // An execution of the top-level call with the harness's own pointers for which
                // the separate cover's condition fails: the record's separate case asks that none
                // returns. The stub theorem's premise is an execution with the caller's values
                // whose pointers are each alone in a tight allocation; the separate cover only
                // shows that one exists, for some values.
                let not_separate = body.insert_assignment(
                    Rvalue::UnaryOp(UnOp::Not, Operand::Copy(Place::from(separate))),
                    source,
                    position,
                );
                let not_separate = body.insert_binary_op(
                    BinOp::BitAnd,
                    Operand::Copy(Place::from(not_separate)),
                    Operand::Copy(Place::from(top)),
                    source,
                    position,
                );
                let not_separate = body.insert_binary_op(
                    BinOp::BitAnd,
                    Operand::Copy(Place::from(not_separate)),
                    Operand::Copy(Place::from(self.fp_sep_own.unwrap())),
                    source,
                    position,
                );
                self.insert_cover(
                    body,
                    Operand::Copy(Place::from(not_separate)),
                    &format!("{}{id}", kani_metadata::FOOTPRINT_PROOF_NOT_SEPARATE_COVER_PREFIX),
                    source,
                    position,
                );
                // An execution of the top-level call that returns with two or more kept new
                // borrows below a `W` the body filled (`watched_fp_keeps_end`'s count), whatever
                // `W`'s permission: the stub theorem covers at most one per instance, so the record
                // can lift the keeps' bound only where none returns.
                let below_model = self.model(KaniModel::WatchedFpKeptBelowOne, vec![]);
                let below = body.new_local(Ty::bool_ty(), span, Mutability::Not);
                body.insert_call(&below_model, source, position, vec![], Place::from(below));
                let below = body.insert_binary_op(
                    BinOp::BitAnd,
                    Operand::Copy(Place::from(below)),
                    Operand::Copy(Place::from(top)),
                    source,
                    position,
                );
                self.insert_cover(
                    body,
                    Operand::Copy(Place::from(below)),
                    &format!("{}{id}", kani_metadata::FOOTPRINT_PROOF_KEPT_BELOW_ONE_COVER_PREFIX),
                    source,
                    position,
                );
            }
            Action::FpLeave => {
                let status = Operand::Copy(Place::from(self.fp_status.unwrap()));
                let model = self.model(KaniModel::WatchedFpLeave, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&model, source, position, vec![status], ret);
            }
            Action::FpLoopMasks { common } => {
                let model = self.model(KaniModel::WatchedFpLoopMasks, vec![]);
                body.insert_call(&model, source, position, vec![], Place::from(common));
            }
            Action::FpInvariantEntry { closure, state } => {
                // Without the function that evaluates the invariant, no evaluation begins: the
                // loop's state would stay unassigned, and the head could assume unchecked clauses.
                let Some(func) = self.invariant_fn(body, closure, span) else {
                    let check_type = &self.pass.unsupported_check_type;
                    body.insert_check(check_type, source, position, None, MSG_INV_ALIAS_NO_CALL);
                    return;
                };
                let begin = self.model(KaniModel::WatchedFpInvBegin, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&begin, source, position, vec![], ret);
                let holds = self.call_invariant(body, closure, func, source, position, span);
                let entry = self.model(KaniModel::WatchedFpInvEntry, vec![]);
                let args = vec![Operand::Move(Place::from(holds))];
                body.insert_call(&entry, source, position, args, Place::from(state));
            }
            Action::FpInvariantAssume { closure, state } => {
                let Some(func) = self.invariant_fn(body, closure, span) else {
                    let check_type = &self.pass.unsupported_check_type;
                    body.insert_check(check_type, source, position, None, MSG_INV_ALIAS_NO_CALL);
                    return;
                };
                let head = self.model(KaniModel::WatchedFpInvHead, vec![]);
                let assume = body.new_local(Ty::bool_ty(), span, Mutability::Not);
                let args = vec![Operand::Copy(Place::from(state))];
                body.insert_call(&head, source, position, args, Place::from(assume));
                let holds = self.call_invariant(body, closure, func, source, position, span);
                let model = self.model(KaniModel::WatchedFpInvAssume, vec![]);
                let ret = unit_place(body, span);
                let args =
                    vec![Operand::Move(Place::from(assume)), Operand::Move(Place::from(holds))];
                body.insert_call(&model, source, position, args, ret);
            }
            Action::FpInvariantLatch { closure, state } => {
                let Some(func) = self.invariant_fn(body, closure, span) else {
                    let check_type = &self.pass.unsupported_check_type;
                    body.insert_check(check_type, source, position, None, MSG_INV_ALIAS_NO_CALL);
                    return;
                };
                let begin = self.model(KaniModel::WatchedFpInvBegin, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&begin, source, position, vec![], ret);
                self.call_invariant(body, closure, func, source, position, span);
                let latch = self.model(KaniModel::WatchedFpInvLatch, vec![]);
                let state_ptr = body.insert_assignment(
                    Rvalue::AddressOf(RawPtrKind::Mut, Place::from(state)),
                    source,
                    position,
                );
                let code = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not);
                let args = vec![Operand::Move(Place::from(state_ptr))];
                body.insert_call(&latch, source, position, args, Place::from(code));
                for (bit, check_type, msg) in [
                    (INV_CODE_ENTRY, &self.pass.check_type, MSG_INV_ALIAS_ENTRY),
                    (INV_CODE_STEP, &self.pass.check_type, MSG_INV_ALIAS_STEP),
                    (INV_CODE_UNDECIDED, &self.pass.unknown_check_type, MSG_INV_ALIAS_UNDECIDED),
                ] {
                    let bit_op = body.new_uint_operand(bit as u128, UintTy::U8, span);
                    let masked = body.insert_binary_op(
                        BinOp::BitAnd,
                        Operand::Copy(Place::from(code)),
                        bit_op,
                        source,
                        position,
                    );
                    let zero = body.new_uint_operand(0, UintTy::U8, span);
                    let ok = body.insert_binary_op(
                        BinOp::Eq,
                        Operand::Move(Place::from(masked)),
                        zero,
                        source,
                        position,
                    );
                    body.insert_check(check_type, source, position, Some(ok), msg);
                }
            }
            Action::FpLoopSetMasks { common } => {
                let model = self.model(KaniModel::WatchedFpLoopSetMasks, vec![]);
                let u64_ty = Ty::unsigned_ty(UintTy::U64);
                let field = |index| {
                    Operand::Copy(Place {
                        local: common,
                        projection: vec![ProjectionElem::Field(index, u64_ty)],
                    })
                };
                let ret = unit_place(body, span);
                body.insert_call(
                    &model,
                    source,
                    position,
                    vec![field(0), field(1), field(2), field(3)],
                    ret,
                );
            }
            Action::FpLoopConsistent {
                snapshot,
                masks,
                tag_local,
                ptr,
                is_write,
                check,
                exact,
            } => {
                let snap = body.insert_assignment(
                    Rvalue::AddressOf(RawPtrKind::Const, Place::from(snapshot)),
                    source,
                    position,
                );
                let u64_ty = Ty::unsigned_ty(UintTy::U64);
                let field = |index| {
                    Operand::Copy(Place {
                        local: masks,
                        projection: vec![ProjectionElem::Field(index, u64_ty)],
                    })
                };
                let mut args = vec![
                    Operand::Move(Place::from(snap)),
                    field(0),
                    field(1),
                    field(2),
                    Operand::Copy(Place::from(tag_local)),
                ];
                let model = match ptr {
                    Some(ptr) => {
                        let pointee =
                            ptr.ty(body.locals()).unwrap().kind().builtin_deref(true).unwrap().ty;
                        args.push(self.raw_ptr_operand(
                            body,
                            Operand::Copy(ptr),
                            pointee,
                            source,
                            position,
                        ));
                        self.model(KaniModel::WatchedFpLoopConsistent, vec![pointee])
                    }
                    None => self.model(KaniModel::WatchedFpLoopConsistentTag, vec![]),
                };
                args.push(bool_operand(is_write, span));
                args.push(bool_operand(check, span));
                args.push(bool_operand(exact, span));
                let ok = body.new_local(Ty::bool_ty(), span, Mutability::Mut);
                body.insert_call(&model, source, position, args, Place::from(ok));
                if check {
                    body.insert_check(
                        &self.pass.unknown_check_type,
                        source,
                        position,
                        Some(ok),
                        MSG_LOOP_CARRIED_ROOTS,
                    );
                }
            }
            Action::FpLoop { at, snapshot, carried } => {
                self.insert_fp_loop(body, at, snapshot, &carried, source, position)
            }
            Action::FpBindTargets { capture } => {
                for (ghost, target) in capture {
                    let ptr = match target {
                        FpTarget::Pointer(place) => self.raw_ptr_operand(
                            body,
                            Operand::Copy(place),
                            Ty::unsigned_ty(UintTy::U8),
                            source,
                            position,
                        ),
                        FpTarget::Address(place) => {
                            self.byte_address(body, place, source, position)
                        }
                    };
                    body.assign_to(
                        Place::from(ghost),
                        Rvalue::Use(ptr, WithRetag::No),
                        source,
                        position,
                    );
                }
            }
            Action::FpReentry { mode } => {
                let status = Operand::Copy(Place::from(self.fp_status.unwrap()));
                // The modes that Kani's contract instrumentation fails, with their own causes,
                // outside specification mode (status 0, where the action checks nothing); the
                // checks below leave them to these.
                let zero = body.new_uint_operand(0, UintTy::U8, span);
                let in_spec =
                    body.insert_binary_op(BinOp::Eq, status.clone(), zero, source, position);
                let mut is_failing = vec![];
                for (code, msg) in [
                    (CONTRACT_MODE_SECOND_CHECK, MSG_FP_SECOND_CHECK),
                    (CONTRACT_MODE_UNENFORCED_CHECK, MSG_FP_UNENFORCED_CHECK),
                ] {
                    let code = body.new_uint_operand(code, UintTy::U8, span);
                    let not_mode = body.insert_binary_op(
                        BinOp::Ne,
                        Operand::Copy(mode.clone()),
                        code.clone(),
                        source,
                        position,
                    );
                    let ok = body.insert_binary_op(
                        BinOp::BitOr,
                        Operand::Copy(Place::from(in_spec)),
                        Operand::Copy(Place::from(not_mode)),
                        source,
                        position,
                    );
                    body.insert_check(
                        &self.pass.unknown_check_type,
                        source,
                        position,
                        Some(ok),
                        msg,
                    );
                    is_failing.push(body.insert_binary_op(
                        BinOp::Eq,
                        Operand::Copy(mode.clone()),
                        code,
                        source,
                        position,
                    ));
                }
                let failing = body.insert_binary_op(
                    BinOp::BitOr,
                    Operand::Copy(Place::from(is_failing[0])),
                    Operand::Copy(Place::from(is_failing[1])),
                    source,
                    position,
                );
                let one = body.new_uint_operand(1, UintTy::U8, span);
                let not_top_call =
                    body.insert_binary_op(BinOp::Ne, status.clone(), one, source, position);
                let not_top = body.insert_binary_op(
                    BinOp::BitOr,
                    Operand::Copy(Place::from(not_top_call)),
                    Operand::Copy(Place::from(failing)),
                    source,
                    position,
                );
                let check = body.new_uint_operand(CONTRACT_MODE_CHECK, UintTy::U8, span);
                let checked = body.insert_binary_op(
                    BinOp::Eq,
                    Operand::Copy(mode.clone()),
                    check,
                    source,
                    position,
                );
                let top_ok = body.insert_binary_op(
                    BinOp::BitOr,
                    Operand::Copy(Place::from(not_top)),
                    Operand::Copy(Place::from(checked)),
                    source,
                    position,
                );
                body.insert_check(
                    &self.pass.unknown_check_type,
                    source,
                    position,
                    Some(top_ok),
                    MSG_FP_TOP_MODE,
                );
                let two = body.new_uint_operand(2, UintTy::U8, span);
                let not_inner_call =
                    body.insert_binary_op(BinOp::Ne, status, two, source, position);
                let not_inner = body.insert_binary_op(
                    BinOp::BitOr,
                    Operand::Copy(Place::from(not_inner_call)),
                    Operand::Copy(Place::from(failing)),
                    source,
                    position,
                );
                let replace = body.new_uint_operand(CONTRACT_MODE_REPLACE, UintTy::U8, span);
                let replaced = body.insert_binary_op(
                    BinOp::Eq,
                    Operand::Copy(mode),
                    replace,
                    source,
                    position,
                );
                let ok = body.insert_binary_op(
                    BinOp::BitOr,
                    Operand::Copy(Place::from(not_inner)),
                    Operand::Copy(Place::from(replaced)),
                    source,
                    position,
                );
                body.insert_check(
                    &self.pass.unknown_check_type,
                    source,
                    position,
                    Some(ok),
                    MSG_FP_RECURSION_INNER,
                );
            }
            Action::FpSetFlag { local, value } => {
                body.assign_to(
                    Place::from(local),
                    Rvalue::Use(bool_operand(value, span), rustc_public::mir::WithRetag::No),
                    source,
                    position,
                );
            }
            Action::FpReturnCheck { flags, msg } => {
                let mut ok = flags[0];
                for flag in &flags[1..] {
                    ok = body.insert_binary_op(
                        BinOp::BitAnd,
                        Operand::Copy(Place::from(ok)),
                        Operand::Copy(Place::from(*flag)),
                        source,
                        position,
                    );
                }
                body.insert_check(&self.pass.unknown_check_type, source, position, Some(ok), msg);
            }
            Action::ForgetLocal { local } => {
                let ptr = self.byte_address(body, Place::from(local), source, position);
                let forget = self.model(KaniModel::AliasingForgetTags, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&forget, source, position, vec![ptr], ret);
            }
            Action::FnAddr { local, func } => {
                body.assign_to(
                    Place::from(local),
                    Rvalue::Cast(CastKind::Transmute, func, Ty::unsigned_ty(UintTy::U64)),
                    source,
                    position,
                );
            }
            Action::TakeRets { callee, targets } => {
                for (index, tag_local) in targets {
                    let ret_tag = self.model(KaniModel::AliasingRetTag, vec![]);
                    let (key, sig) = call_key_operands(body, &callee, span);
                    let args =
                        vec![key, sig, body.new_uint_operand(index as u128, UintTy::Usize, span)];
                    body.insert_call(&ret_tag, source, position, args, Place::from(tag_local));
                }
                let end_ret = self.model(KaniModel::AliasingEndRet, vec![]);
                let ret = unit_place(body, span);
                body.insert_call(&end_ret, source, position, vec![], ret);
            }
        }
    }

    /// A cover of footprint contracts of `cond` with the description `msg`
    /// (`kani::internal::footprint_cover`: a property class that `kani::cover!` cannot produce).
    fn insert_cover(
        &self,
        body: &mut MutableBody,
        cond: Operand,
        msg: &str,
        source: &mut SourceInstruction,
        position: InsertPosition,
    ) {
        let span = body.blocks()[0].terminator.source_info.span;
        let def = self.pass.kani_functions[&KaniFunction::Hook(KaniHook::FootprintCover)];
        let cover = Instance::resolve(def, &GenericArgs(vec![])).unwrap();
        let msg = body.new_str_operand(msg, span);
        let ret = unit_place(body, span);
        body.insert_call(&cover, source, position, vec![cond, msg], ret);
    }

    /// Assert that a write did not write read-only memory, which the borrow rules may allow
    /// (`ACCESS_READ_ONLY`): only the accesses whose models return it, those of
    /// `aliasing_access_bytes`, check it (a deallocation checks it at its own lowering; a footprint
    /// stub's replay does not, since a footprint may declare a write that the function never
    /// makes).
    fn insert_read_only_check(
        &self,
        body: &mut MutableBody,
        code: Local,
        is_write: bool,
        source: &mut SourceInstruction,
        position: InsertPosition,
    ) {
        if is_write {
            self.insert_ub_check(body, code, ACCESS_READ_ONLY, MSG_READ_ONLY, source, position);
        }
    }

    /// Assert that the result of an access breaks no rule.
    fn insert_access_checks(
        &self,
        body: &mut MutableBody,
        code: Local,
        is_write: bool,
        source: &mut SourceInstruction,
        position: InsertPosition,
    ) {
        self.insert_access_checks_labeled(body, code, is_write, None, source, position);
    }

    /// `insert_access_checks`, with the messages of undefined behavior ending with `label` if
    /// there is one, a label the access always has (the replay of a footprint stub); otherwise
    /// with the labels of the over-approximation the run is under (`insert_ub_check`).
    fn insert_access_checks_labeled(
        &self,
        body: &mut MutableBody,
        code: Local,
        is_write: bool,
        label: Option<&str>,
        source: &mut SourceInstruction,
        position: InsertPosition,
    ) {
        let ub = [
            (ACCESS_INVALIDATED, MSG_INVALIDATED),
            (ACCESS_NOT_EXPOSED, MSG_NOT_EXPOSED),
            // A read can break a protector too: it disables a protected Active reference.
            (ACCESS_PROTECTOR, MSG_PROTECTOR),
            (ACCESS_WRITE_FROZEN, MSG_WRITE_FROZEN),
        ];
        for (bad, msg) in ub.into_iter().take(if is_write { 4 } else { 3 }) {
            self.insert_ub_check_labeled(body, code, bad, msg, label, source, position);
        }
        let span = source.span(body.blocks());
        // The footprint results only occur with footprints (`kani_aliasing_footprint!`).
        let watched = [
            (ACCESS_UNKNOWN_MANY_EXPOSED, MSG_UNKNOWN_MANY_EXPOSED),
            (ACCESS_UNKNOWN_FOOTPRINT_WILD, MSG_FP_WILD),
            (ACCESS_UNKNOWN_FOOTPRINT_FREE, MSG_FP_FREE),
            (ACCESS_UNKNOWN_FOOTPRINT_POST, MSG_FP_POST),
        ];
        let extra: &[(u8, &str)] = match (self.pass.watched, self.fp.enabled) {
            (true, true) => &watched,
            (true, false) => &watched[..1],
            (false, _) => &[],
        };
        // With `assume1`, each "cannot check" result is asserted without an assumption, and one
        // assumption of their conjunction follows: the results exclude each other, so the same
        // checks fail and the same executions go on. CBMC conjoins every assumption before an
        // assertion into that assertion's formula (`convert_assertions`), so each assumption
        // whose condition is not constant costs a clause in every later assertion.
        // With `poison` (watched-tag monitor), no assumption at all: after a "cannot check" result
        // the monitor answers `OK` to every later access of the run instead (`watched_poison`),
        // which reports the same checks as the assumption would, see `watched_opts`.
        let poison = self.pass.watched && cost_opt("poison");
        let one_assume = cost_opt("assume1") && !poison;
        let mut decided_all: Option<Local> = None;
        for (unknown, msg) in UNKNOWN_RESULTS.iter().chain(extra).copied() {
            let unknown_op = body.new_uint_operand(unknown as u128, UintTy::U8, span);
            let decided = body.insert_binary_op(
                BinOp::Ne,
                Operand::Copy(Place::from(code)),
                unknown_op,
                source,
                position,
            );
            if poison {
                body.insert_check(&self.pass.check_type, source, position, Some(decided), msg);
            } else if one_assume {
                let unknown_op = body.new_uint_operand(unknown as u128, UintTy::U8, span);
                let decided_copy = body.insert_binary_op(
                    BinOp::Ne,
                    Operand::Copy(Place::from(code)),
                    unknown_op,
                    source,
                    position,
                );
                decided_all = Some(match decided_all {
                    None => decided_copy,
                    Some(previous) => body.insert_binary_op(
                        BinOp::BitAnd,
                        Operand::Copy(Place::from(previous)),
                        Operand::Copy(Place::from(decided_copy)),
                        source,
                        position,
                    ),
                });
                body.insert_check(&self.pass.check_type, source, position, Some(decided), msg);
            } else {
                body.insert_check(
                    &self.pass.unknown_check_type,
                    source,
                    position,
                    Some(decided),
                    msg,
                );
            }
        }
        if let Some(all) = decided_all {
            let def = self.pass.kani_functions[&KaniHook::Assume.into()];
            let assume = Instance::resolve(def, &GenericArgs(vec![])).unwrap();
            let ret = unit_place(body, span);
            body.insert_call(&assume, source, position, vec![Operand::Move(Place::from(all))], ret);
        }
    }

    /// Fail as unsupported if `value` is `undecided`; with `stop`, the execution also stops
    /// there.
    #[allow(clippy::too_many_arguments)]
    fn insert_decided_check(
        &self,
        body: &mut MutableBody,
        value: Local,
        undecided: u8,
        msg: &str,
        stop: bool,
        source: &mut SourceInstruction,
        position: InsertPosition,
    ) {
        let span = source.span(body.blocks());
        let undecided = body.new_uint_operand(undecided as u128, UintTy::U8, span);
        let decided = body.insert_binary_op(
            BinOp::Ne,
            Operand::Copy(Place::from(value)),
            undecided,
            source,
            position,
        );
        let check_type = if stop { &self.pass.unknown_check_type } else { &self.pass.check_type };
        body.insert_check(check_type, source, position, Some(decided), msg);
    }

    /// Whether the tracked byte is inside an `UnsafeCell` of the referent `ptr` points to (a raw
    /// pointer to `ty`), for cells that are not a mask: from the byte's index in the referent
    /// (`AliasingCellIndex`), compared with the runs of `Cells::Runs`, or given by the referent's
    /// vtable for `Cells::Dyn` (`AliasingDynCells`). A `bool` local, and for a trait object a
    /// `bool` local that is false where the vtable does not tell. Where the tracked byte is not in
    /// the referent the answer does not matter: the models use it only where the reference covers
    /// the tracked byte.
    #[allow(clippy::too_many_arguments)]
    fn cell_here(
        &self,
        body: &mut MutableBody,
        cells: &Cells,
        enabled: &Operand,
        ptr: Local,
        ty: Ty,
        source: &mut SourceInstruction,
        position: InsertPosition,
    ) -> (Local, Option<Local>) {
        let span = source.span(body.blocks());
        let index = body.new_local(Ty::usize_ty(), span, Mutability::Not);
        let cell_index = self.model(KaniModel::AliasingCellIndex, vec![ty]);
        body.insert_call(
            &cell_index,
            source,
            position,
            vec![Operand::Copy(Place::from(ptr))],
            Place::from(index),
        );
        match cells {
            Cells::Runs(runs) => (self.in_runs(body, runs, index, ptr, source, position), None),
            Cells::Dyn => {
                let def = self.pass.kani_functions[&KaniFunction::Hook(KaniHook::AliasingDynCells)];
                let args = GenericArgs(vec![GenericArgKind::Type(ty)]);
                let hook = Instance::resolve(def, &args).unwrap();
                let status = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not);
                // Only a pointer in the active variant has a vtable to read.
                body.insert_call(
                    &hook,
                    source,
                    position,
                    vec![
                        enabled.clone(),
                        Operand::Copy(Place::from(ptr)),
                        Operand::Copy(Place::from(index)),
                    ],
                    Place::from(status),
                );
                let one = body.new_uint_operand(1, UintTy::U8, span);
                let cell = body.insert_binary_op(
                    BinOp::Eq,
                    Operand::Copy(Place::from(status)),
                    one,
                    source,
                    position,
                );
                let two = body.new_uint_operand(2, UintTy::U8, span);
                let known = body.insert_binary_op(
                    BinOp::Ne,
                    Operand::Copy(Place::from(status)),
                    two,
                    source,
                    position,
                );
                (cell, Some(known))
            }
            Cells::Mask(_) => unreachable!("a mask is passed to the models as it is"),
        }
    }

    /// Whether the byte at `index` of the referent `ptr` points to is in one of `runs`
    /// (`cell_layout`): a `bool` local. A run without a count is the slice at the referent's tail:
    /// it has as many copies as the slice has elements, the metadata of `ptr`, and the bytes
    /// after them (the referent's trailing padding) are in no run.
    fn in_runs(
        &self,
        body: &mut MutableBody,
        runs: &[CellRun],
        index: Local,
        ptr: Local,
        source: &mut SourceInstruction,
        position: InsertPosition,
    ) -> Local {
        let span = source.span(body.blocks());
        let idx = || Operand::Copy(Place::from(index));
        let mut hits: Vec<Local> = vec![];
        // `value` in `[lo, hi)`, the bound 0 left out.
        let in_range = |body: &mut MutableBody,
                        value: Operand,
                        lo: u64,
                        hi: u64,
                        source: &mut SourceInstruction|
         -> Local {
            let lo_op = body.new_uint_operand(lo as u128, UintTy::Usize, span);
            let hi_op = body.new_uint_operand(hi as u128, UintTy::Usize, span);
            let below = body.insert_binary_op(BinOp::Lt, value.clone(), hi_op, source, position);
            if lo == 0 {
                return below;
            }
            let above = body.insert_binary_op(BinOp::Ge, value, lo_op, source, position);
            body.insert_binary_op(
                BinOp::BitAnd,
                Operand::Copy(Place::from(above)),
                Operand::Copy(Place::from(below)),
                source,
                position,
            )
        };
        for run in runs {
            if let Some((lo, hi)) = run.as_range() {
                hits.push(in_range(body, idx(), lo, hi, source));
                continue;
            }
            let start = body.new_uint_operand(run.start as u128, UintTy::Usize, span);
            // Wraps where the byte is before the run, which the bound below then excludes.
            let rel = body.insert_binary_op(BinOp::Sub, idx(), start.clone(), source, position);
            let in_bounds = match run.count {
                Some(count) => {
                    let end =
                        body.new_uint_operand((run.stride * count) as u128, UintTy::Usize, span);
                    body.insert_binary_op(
                        BinOp::Lt,
                        Operand::Copy(Place::from(rel)),
                        end,
                        source,
                        position,
                    )
                }
                None => {
                    // The slice's length times the stride. A product that wraps (a length no
                    // reference can have) only makes the run shorter; the byte must also be at
                    // or past the run's start, which a wrapped `rel` does not say.
                    let len = body.insert_assignment(
                        Rvalue::UnaryOp(UnOp::PtrMetadata, Operand::Copy(Place::from(ptr))),
                        source,
                        position,
                    );
                    let stride = body.new_uint_operand(run.stride as u128, UintTy::Usize, span);
                    let end = body.insert_binary_op(
                        BinOp::Mul,
                        Operand::Copy(Place::from(len)),
                        stride,
                        source,
                        position,
                    );
                    let below = body.insert_binary_op(
                        BinOp::Lt,
                        Operand::Copy(Place::from(rel)),
                        Operand::Copy(Place::from(end)),
                        source,
                        position,
                    );
                    let after = body.insert_binary_op(BinOp::Ge, idx(), start, source, position);
                    body.insert_binary_op(
                        BinOp::BitAnd,
                        Operand::Copy(Place::from(after)),
                        Operand::Copy(Place::from(below)),
                        source,
                        position,
                    )
                }
            };
            let at = if run.stride.is_power_of_two() {
                let mask = body.new_uint_operand((run.stride - 1) as u128, UintTy::Usize, span);
                body.insert_binary_op(
                    BinOp::BitAnd,
                    Operand::Copy(Place::from(rel)),
                    mask,
                    source,
                    position,
                )
            } else {
                let stride = body.new_uint_operand(run.stride as u128, UintTy::Usize, span);
                body.insert_binary_op(
                    BinOp::Rem,
                    Operand::Copy(Place::from(rel)),
                    stride,
                    source,
                    position,
                )
            };
            let mut inner_hit: Option<Local> = None;
            for (lo, hi) in &run.inner {
                let hit = in_range(body, Operand::Copy(Place::from(at)), *lo, *hi, source);
                inner_hit = Some(match inner_hit {
                    None => hit,
                    Some(previous) => body.insert_binary_op(
                        BinOp::BitOr,
                        Operand::Copy(Place::from(previous)),
                        Operand::Copy(Place::from(hit)),
                        source,
                        position,
                    ),
                });
            }
            let inner_hit = inner_hit.expect("a run has cells");
            hits.push(body.insert_binary_op(
                BinOp::BitAnd,
                Operand::Copy(Place::from(in_bounds)),
                Operand::Copy(Place::from(inner_hit)),
                source,
                position,
            ));
        }
        let mut hits = hits.into_iter();
        let first = hits.next().expect("cells as runs have at least one run");
        hits.fold(first, |acc, hit| {
            body.insert_binary_op(
                BinOp::BitOr,
                Operand::Copy(Place::from(acc)),
                Operand::Copy(Place::from(hit)),
                source,
                position,
            )
        })
    }

    /// `enabled`, and `known` if there is one (a vtable that tells the referent's cells).
    fn and_known(
        &self,
        body: &mut MutableBody,
        enabled: Operand,
        known: Option<Local>,
        source: &mut SourceInstruction,
        position: InsertPosition,
    ) -> Operand {
        match known {
            None => enabled,
            Some(known) => Operand::Copy(Place::from(body.insert_binary_op(
                BinOp::BitAnd,
                enabled,
                Operand::Copy(Place::from(known)),
                source,
                position,
            ))),
        }
    }

    /// A `bool` operand that is true if every place of `guard` has its variant. The discriminant
    /// is compared as `u128`, which holds every discriminant type exactly.
    fn guard_operand(
        &self,
        body: &mut MutableBody,
        guard: &Guard,
        source: &mut SourceInstruction,
        position: InsertPosition,
    ) -> Operand {
        let span = source.span(body.blocks());
        let mut enabled: Option<Local> = None;
        for (place, discr) in guard {
            let value =
                body.insert_assignment(Rvalue::Discriminant(place.clone()), source, position);
            let value = body.insert_assignment(
                Rvalue::Cast(
                    CastKind::IntToInt,
                    Operand::Copy(Place::from(value)),
                    Ty::unsigned_ty(UintTy::U128),
                ),
                source,
                position,
            );
            let expected = body.new_uint_operand(*discr, UintTy::U128, span);
            let is_variant = body.insert_binary_op(
                BinOp::Eq,
                Operand::Copy(Place::from(value)),
                expected,
                source,
                position,
            );
            enabled = Some(match enabled {
                None => is_variant,
                Some(previous) => body.insert_binary_op(
                    BinOp::BitAnd,
                    Operand::Copy(Place::from(previous)),
                    Operand::Copy(Place::from(is_variant)),
                    source,
                    position,
                ),
            });
        }
        enabled.map_or_else(|| bool_operand(true, span), |local| Operand::Copy(Place::from(local)))
    }

    /// Assert that the `u8` in `value` is not `bad`.
    /// The lowering of `Action::FpLoop` (see `kani_aliasing_footprint!`'s loops).
    fn insert_fp_loop(
        &self,
        body: &mut MutableBody,
        at: FpLoopAt,
        snapshot: Local,
        lc: &LoopCarried,
        source: &mut SourceInstruction,
        position: InsertPosition,
    ) {
        let span = source.span(body.blocks());
        let u8_ty = Ty::unsigned_ty(UintTy::U8);
        let snap = body.insert_assignment(
            Rvalue::AddressOf(RawPtrKind::Const, Place::from(snapshot)),
            source,
            position,
        );
        let snap = || Operand::Copy(Place::from(snap));
        // The carried pointer at `place` as a raw pointer, with its pointee.
        let pointer = |this: &Self, body: &mut MutableBody, place: &Place, source: &mut _| {
            let pointee = place.ty(body.locals()).unwrap().kind().builtin_deref(true).unwrap().ty;
            let ptr =
                this.raw_ptr_operand(body, Operand::Copy(place.clone()), pointee, source, position);
            (ptr, pointee)
        };
        if at == FpLoopAt::Head {
            let begin = self.model(KaniModel::WatchedFpLoopBegin, vec![]);
            let ret = unit_place(body, span);
            body.insert_call(&begin, source, position, vec![snap()], ret);
            for (tag_local, place, _) in &lc.carried {
                let (ptr, pointee) = pointer(self, body, place, source);
                let model = self.model(KaniModel::WatchedFpLoopTag, vec![pointee]);
                body.insert_call(
                    &model,
                    source,
                    position,
                    vec![snap(), ptr],
                    Place::from(*tag_local),
                );
            }
            return;
        }
        if at == FpLoopAt::HeadAfter {
            let fill = self.model(KaniModel::WatchedFpLoopFill, vec![]);
            let ret = unit_place(body, span);
            body.insert_call(&fill, source, position, vec![], ret);
        }
        let check = at != FpLoopAt::HeadAfter;
        for (tag_local, place, is_write) in &lc.carried {
            let (ptr, pointee) = pointer(self, body, place, source);
            let model = self.model(KaniModel::WatchedFpLoopClause, vec![pointee]);
            let code = body.new_local(u8_ty, span, Mutability::Not);
            let args = vec![
                Operand::Copy(Place::from(*tag_local)),
                ptr,
                bool_operand(*is_write, span),
                bool_operand(check, span),
            ];
            body.insert_call(&model, source, position, args, Place::from(code));
            if check {
                for (bad, msg) in [(1, MSG_LOOP_CARRIED_KNOWN), (2, MSG_LOOP_CARRIED_USABLE)] {
                    let bad = body.new_uint_operand(bad, UintTy::U8, span);
                    let ok = body.insert_binary_op(
                        BinOp::Ne,
                        Operand::Copy(Place::from(code)),
                        bad,
                        source,
                        position,
                    );
                    body.insert_check(
                        &self.pass.unknown_check_type,
                        source,
                        position,
                        Some(ok),
                        msg,
                    );
                }
            }
        }
        // The keys of the pointers: where the loop starts, all of them, recorded; elsewhere the
        // carried ones', and the recorded ones of the others, which the loop does not change.
        let mut keys: Vec<Local> = vec![];
        for (index, (tag_local, place)) in lc
            .carried
            .iter()
            .map(|(tag_local, place, _)| (*tag_local, Some(place)))
            .chain(lc.fixed.iter().map(|(tag_local, place)| (*tag_local, place.as_ref())))
            .enumerate()
        {
            if at != FpLoopAt::Entry && index >= lc.carried.len() {
                keys.push(lc.entry_keys[index]);
                continue;
            }
            let key = if at == FpLoopAt::Entry {
                lc.entry_keys[index]
            } else {
                body.new_local(u8_ty, span, Mutability::Not)
            };
            let tag = Operand::Copy(Place::from(tag_local));
            match place {
                Some(place) => {
                    let (ptr, pointee) = pointer(self, body, place, source);
                    let model = self.model(KaniModel::WatchedFpLoopKey, vec![pointee]);
                    body.insert_call(&model, source, position, vec![tag, ptr], Place::from(key));
                }
                None => {
                    let model = self.model(KaniModel::WatchedFpLoopKeyTag, vec![]);
                    body.insert_call(&model, source, position, vec![tag], Place::from(key));
                }
            }
            keys.push(key);
        }
        for (a, b, with_w, held) in &lc.rels {
            let (ka, kb) =
                (Operand::Copy(Place::from(keys[*a])), Operand::Copy(Place::from(keys[*b])));
            if at == FpLoopAt::Entry {
                let model = self.model(KaniModel::WatchedFpLoopRel, vec![]);
                let args = vec![snap(), ka, kb, bool_operand(*with_w, span)];
                body.insert_call(&model, source, position, args, Place::from(*held));
                continue;
            }
            let model = self.model(KaniModel::WatchedFpLoopRelClause, vec![]);
            let ok = body.new_local(Ty::bool_ty(), span, Mutability::Not);
            let args = vec![
                snap(),
                Operand::Copy(Place::from(*held)),
                ka,
                kb,
                bool_operand(*with_w, span),
                bool_operand(check, span),
            ];
            body.insert_call(&model, source, position, args, Place::from(ok));
            if check {
                body.insert_check(
                    &self.pass.unknown_check_type,
                    source,
                    position,
                    Some(ok),
                    MSG_LOOP_CARRIED_RELATION,
                );
            }
        }
    }

    /// The label of the reports of a footprint stub's replayed item whose call has the span `span`
    /// (`alarm_replay_label_text`), with the item's `unit` and kind (`Action::FpItem`): the item as
    /// the footprint writes it, from the text of its source, which the span covers, and the
    /// function's name.
    fn fp_replay_label(&self, span: Span, unit: u8, is_write: bool) -> String {
        let function =
            self.fp.stub.as_ref().map_or("the function", |stub| stub.owner_name.as_str());
        let span = rustc_internal::internal(self.tcx, span);
        // The item as written; else its kind and source, with `[..]` for a range.
        let item =
            footprint_item_text(self.tcx, span).filter(|text| text.len() <= 80).or_else(|| {
                let source = self.tcx.sess.source_map().span_to_snippet(span).ok();
                let source = source.filter(|text| !text.is_empty() && text.len() <= 80)?;
                let kind = if unit == 4 {
                    "frees"
                } else if is_write {
                    "wr"
                } else {
                    "rd"
                };
                let range = if unit == 1 || unit == 2 { "[..]" } else { "" };
                Some(format!("{kind}({source}{range})"))
            });
        alarm_replay_label_text(function, item.as_deref().unwrap_or("this item"))
    }

    /// Assert that the access result in `value` is not the undefined behavior `bad`, with the
    /// check that names the over-approximation a report is computed under (`ub_check_type`).
    fn insert_ub_check(
        &self,
        body: &mut MutableBody,
        value: Local,
        bad: u8,
        msg: &str,
        source: &mut SourceInstruction,
        position: InsertPosition,
    ) {
        self.insert_ub_check_labeled(body, value, bad, msg, None, source, position);
    }

    /// `insert_ub_check`, or with a label the access always has: then the message ends with it,
    /// and the check is a plain one (`check_type`).
    #[allow(clippy::too_many_arguments)]
    fn insert_ub_check_labeled(
        &self,
        body: &mut MutableBody,
        value: Local,
        bad: u8,
        msg: &str,
        label: Option<&str>,
        source: &mut SourceInstruction,
        position: InsertPosition,
    ) {
        let (check_type, msg) = match label {
            Some(label) => (&self.pass.check_type, format!("{msg}. {label}")),
            None => (&self.pass.ub_check_type, msg.to_string()),
        };
        let msg = msg.as_str();
        let span = source.span(body.blocks());
        let bad = body.new_uint_operand(bad as u128, UintTy::U8, span);
        let ok = body.insert_binary_op(
            BinOp::Ne,
            Operand::Copy(Place::from(value)),
            bad,
            source,
            position,
        );
        body.insert_check(check_type, source, position, Some(ok), msg);
    }

    fn tag_operand(
        &self,
        body: &mut MutableBody,
        tag: TagValue,
        source: &mut SourceInstruction,
        position: InsertPosition,
    ) -> Operand {
        let span = source.span(body.blocks());
        match tag {
            TagValue::Const(value) => body.new_uint_operand(value as u128, UintTy::U8, span),
            TagValue::Local(local) => Operand::Copy(Place::from(local)),
            TagValue::Load(place) => {
                let slot = self.byte_address(body, place, source, position);
                let tag = body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not);
                let load = self.model(KaniModel::AliasingLoadTag, vec![]);
                let args = vec![slot];
                body.insert_call(&load, source, position, args, Place::from(tag));
                Operand::Copy(Place::from(tag))
            }
        }
    }

    /// A local holding `&raw const place`. The address of `*p`, for a reference or raw pointer
    /// `p`, is `p` itself: computing it without a dereference avoids the validity checks that a
    /// dereference gets, which fail for pointers in inactive enum variants that guarded actions
    /// skip.
    fn address_of(
        &self,
        body: &mut MutableBody,
        place: Place,
        source: &mut SourceInstruction,
        position: InsertPosition,
    ) -> Local {
        if let Some((ProjectionElem::Deref, prefix)) = place.projection.split_last() {
            let pointer = Place { local: place.local, projection: prefix.to_vec() };
            let pointer_ty = pointer.ty(body.locals()).unwrap();
            if is_pointer(pointer_ty) {
                let pointee = pointer_ty.kind().builtin_deref(true).unwrap().ty;
                return body.insert_assignment(
                    Rvalue::Cast(
                        CastKind::Transmute,
                        Operand::Copy(pointer),
                        Ty::new_ptr(pointee, Mutability::Not),
                    ),
                    source,
                    position,
                );
            }
        }
        body.insert_assignment(Rvalue::AddressOf(RawPtrKind::Const, place), source, position)
    }

    /// A `*const u8` with the address of `place`.
    fn byte_address(
        &self,
        body: &mut MutableBody,
        place: Place,
        source: &mut SourceInstruction,
        position: InsertPosition,
    ) -> Operand {
        let ptr =
            body.insert_assignment(Rvalue::AddressOf(RawPtrKind::Const, place), source, position);
        let cast = body.insert_ptr_cast(
            Operand::Move(Place::from(ptr)),
            Ty::unsigned_ty(UintTy::U8),
            Mutability::Not,
            source,
            position,
        );
        Operand::Move(Place::from(cast))
    }

    /// A raw pointer to `elem` with the address of the pointer or reference `ptr`.
    fn raw_ptr_operand(
        &self,
        body: &mut MutableBody,
        ptr: Operand,
        elem: Ty,
        source: &mut SourceInstruction,
        position: InsertPosition,
    ) -> Operand {
        let ptr_ty = ptr.ty(body.locals()).unwrap();
        if ptr_ty == Ty::new_ptr(elem, Mutability::Not) {
            ptr
        } else if ptr_ty.kind().is_raw_ptr() {
            let cast = body.insert_ptr_cast(ptr, elem, Mutability::Not, source, position);
            Operand::Move(Place::from(cast))
        } else {
            // A reference: take the address of its referent.
            let (Operand::Copy(place) | Operand::Move(place)) = ptr else {
                unreachable!("constant reference passed to a memory intrinsic")
            };
            let mut referent = place;
            referent.projection.push(ProjectionElem::Deref);
            let raw = body.insert_assignment(
                Rvalue::AddressOf(RawPtrKind::Const, referent),
                source,
                position,
            );
            let raw_ty =
                Ty::new_ptr(ptr_ty.kind().builtin_deref(true).unwrap().ty, Mutability::Not);
            if raw_ty == Ty::new_ptr(elem, Mutability::Not) {
                Operand::Move(Place::from(raw))
            } else {
                let cast = body.insert_ptr_cast(
                    Operand::Move(Place::from(raw)),
                    elem,
                    Mutability::Not,
                    source,
                    position,
                );
                Operand::Move(Place::from(cast))
            }
        }
    }

    /// The `usable` clauses of the loop made of the blocks `in_loop` (see `Action::LoopUsable`):
    /// the tag locals of the pointers that the loop does not reassign (`written`) and that the
    /// blocks reachable from the loop's exits, before the loop runs again, access through, each
    /// with whether one of those accesses may write. An access is an assignment to, a read of,
    /// a reborrow of, or a drop of a place behind the pointer; creating a raw pointer is not.
    fn loop_usable(
        &self,
        body: &MutableBody,
        blocks: &[rustc_public::mir::BasicBlock],
        in_loop: &HashSet<usize>,
        written: &HashSet<Local>,
    ) -> Vec<(Local, bool)> {
        struct Uses<'b, 'a, 'tcx> {
            this: &'b Instrumenter<'a, 'tcx>,
            body: &'b MutableBody,
            written: &'b HashSet<Local>,
            found: Vec<(Local, bool)>,
        }
        impl MirVisitor for Uses<'_, '_, '_> {
            fn visit_statement(&mut self, stmt: &Statement, location: Location) {
                if matches!(
                    stmt.kind,
                    StatementKind::FakeRead(..)
                        | StatementKind::PlaceMention(_)
                        | StatementKind::AscribeUserType { .. }
                ) {
                    return;
                }
                self.super_statement(stmt, location)
            }
            fn visit_rvalue(&mut self, rvalue: &Rvalue, location: Location) {
                if matches!(rvalue, Rvalue::AddressOf(..)) {
                    return;
                }
                self.super_rvalue(rvalue, location)
            }
            fn visit_place(&mut self, place: &Place, ptx: PlaceContext, _location: Location) {
                if !place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref))
                    || self.written.contains(&place.local)
                    || self.this.spec_locals.contains(&place.local)
                {
                    return;
                }
                if let Some(TagValue::Local(tag)) = self.this.place_tag(self.body, place) {
                    match self.found.iter_mut().find(|(known, _)| *known == tag) {
                        Some((_, write)) => *write |= ptx.is_mutating(),
                        None => self.found.push((tag, ptx.is_mutating())),
                    }
                }
            }
        }
        let mut after = HashSet::new();
        let mut stack: Vec<usize> = in_loop
            .iter()
            .flat_map(|bb| blocks[*bb].terminator.successors())
            .filter(|bb| !in_loop.contains(bb))
            .collect();
        while let Some(bb) = stack.pop() {
            if !in_loop.contains(&bb) && after.insert(bb) {
                stack.extend(blocks[bb].terminator.successors());
            }
        }
        let mut uses = Uses { this: self, body, written, found: vec![] };
        let mut after: Vec<usize> = after.into_iter().collect();
        after.sort();
        for bb in after {
            uses.visit_basic_block(&blocks[bb]);
        }
        uses.found.sort();
        uses.found
    }

    /// With footprints: release the locals whose address only the program's loop
    /// specifications take, whose pointers then have tag locals. A loop invariant's closure
    /// captures the values it reads by shared reference (`loop_invariant_locals`), and the binding
    /// of a loop modifies clause holds pointers to the clause's targets (`loop_modifies_bindings`).
    /// Neither is part of the program's execution: the invariant is evaluated in specification
    /// mode, and codegen does not generate the binding. So no pointer of the program points to
    /// such a local, and its tag locals see every write of the program to it. CBMC writes the
    /// targets of a modifies clause too, when it havocs the loop's write set at the head: they
    /// count as written by every loop with a contract (`binding_targets`).
    fn release_spec_addresses(&mut self, body: &MutableBody) {
        let dead = constant_dead_blocks(body.blocks());
        let statements = || {
            body.blocks()
                .iter()
                .enumerate()
                .filter(|(bb, _)| !dead.contains(bb))
                .flat_map(|(_, block)| &block.statements)
        };
        let mut program: HashSet<Local> = HashSet::new();
        let mut spec: HashSet<Local> = HashSet::new();
        let mut targets: HashSet<Local> = HashSet::new();
        for stmt in statements() {
            let StatementKind::Assign(lhs, rvalue) = &stmt.kind else { continue };
            let (place, shared) = match rvalue {
                Rvalue::Ref(_, kind, place) => (place, matches!(kind, BorrowKind::Shared)),
                Rvalue::AddressOf(kind, place) => (place, matches!(kind, RawPtrKind::Const)),
                _ => continue,
            };
            if place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref)) {
                continue;
            }
            let whole = lhs.projection.is_empty();
            if whole
                && (self.modifies_bindings.contains(&lhs.local)
                    || self.modifies_temps.contains(&lhs.local))
            {
                spec.insert(place.local);
                targets.insert(place.local);
            } else if whole && shared && self.spec_locals.contains(&lhs.local) {
                spec.insert(place.local);
            } else {
                program.insert(place.local);
            }
        }
        for local in spec.difference(&program) {
            self.address_taken.remove(local);
            self.in_memory.remove(local);
        }
        self.binding_targets = targets.difference(&program).copied().collect();
    }

    /// For each tag local of a pointer the checks can name outside enum variants (and not in
    /// memory), the pointer's place (`loop_roots`).
    fn root_pointers(&self, body: &MutableBody) -> HashMap<Local, Place> {
        self.tags
            .iter()
            .filter(|((local, _), _)| !self.in_memory.contains(local))
            .filter_map(|((local, path), tag_local)| {
                let (place, guard) = self.path_place(*local, body.locals()[*local].ty, path)?;
                let deref = place.ty(body.locals()).ok()?.kind().builtin_deref(true).is_some();
                (guard.is_empty() && deref).then_some((*tag_local, place))
            })
            .collect()
    }

    /// The locals of the original body that hold one `usize` constant wherever the body reads them
    /// (`RootParts`): neither an argument, whose value on entry is the caller's, nor the return
    /// place, with no address taken (`in_memory`), and with every write to it an assignment of that
    /// same constant to the whole local. Any other write rules it out: an assignment of another
    /// value or to a projection of it, a call's destination, an output of inline assembly or a
    /// `SetDiscriminant`. A local that does not count gives no part, and the root counts for its
    /// whole pointee.
    fn constant_index_locals(
        &self,
        blocks: &[rustc_public::mir::BasicBlock],
        arg_count: usize,
    ) -> HashMap<Local, u64> {
        // The value every write gives each local written so far, `None` if some write gives
        // another or an unknown one.
        let mut values: HashMap<Local, Option<u64>> = HashMap::new();
        let mut write = |local: Local, value: Option<u64>| {
            let known = values.entry(local).or_insert(value);
            if *known != value {
                *known = None;
            }
        };
        for block in blocks {
            for stmt in &block.statements {
                match &stmt.kind {
                    StatementKind::Assign(lhs, rvalue) => {
                        let value = match rvalue {
                            Rvalue::Use(Operand::Constant(constant), _)
                                if lhs.projection.is_empty()
                                    && constant.const_.ty().kind()
                                        == TyKind::RigidTy(RigidTy::Uint(UintTy::Usize)) =>
                            {
                                constant.const_.eval_target_usize().ok()
                            }
                            _ => None,
                        };
                        write(lhs.local, value);
                    }
                    StatementKind::SetDiscriminant { place, .. } => write(place.local, None),
                    _ => {}
                }
            }
            match &block.terminator.kind {
                TerminatorKind::Call { destination, .. } => write(destination.local, None),
                TerminatorKind::InlineAsm { operands, .. } => {
                    for operand in operands {
                        if let Some(place) = &operand.out_place {
                            write(place.local, None);
                        }
                    }
                }
                _ => {}
            }
        }
        values
            .into_iter()
            .filter(|(local, _)| {
                *local > arg_count && *local < self.locals.len() && !self.in_memory.contains(local)
            })
            .filter_map(|(local, value)| Some((local, value?)))
            .collect()
    }

    /// The places that raw borrows of a local's own memory (`&raw mut z`, `&raw const z.f`)
    /// borrow, by the tag locals of the locals outside memory that they assign: such a pointer has
    /// the root tag of the local's allocation, which alone names no object (see `loop_roots`).
    /// Only for a local that every assignment gives a raw borrow of the same place: the place is
    /// then that of every pointer the local holds.
    fn raw_borrow_places(&self, body: &MutableBody) -> HashMap<Local, Place> {
        // For each local, the place of its raw borrows, or `None` if some assignment of it is
        // another one (a call's destination, any other rvalue, a raw borrow of another place).
        let mut places: HashMap<Local, Option<Place>> = HashMap::new();
        for block in body.blocks() {
            for stmt in &block.statements {
                if let StatementKind::Assign(lhs, rvalue) = &stmt.kind {
                    let borrowed = match rvalue {
                        Rvalue::AddressOf(_, place)
                            if lhs.projection.is_empty()
                                && !place
                                    .projection
                                    .iter()
                                    .any(|e| matches!(e, ProjectionElem::Deref)) =>
                        {
                            Some(place.clone())
                        }
                        _ => None,
                    };
                    let entry = places.entry(lhs.local).or_insert_with(|| borrowed.clone());
                    if *entry != borrowed {
                        *entry = None;
                    }
                }
            }
            if let TerminatorKind::Call { destination, .. } = &block.terminator.kind {
                places.insert(destination.local, None);
            }
        }
        // An argument holds the caller's value before any assignment, the return place the
        // callee's.
        places
            .into_iter()
            .filter(|(local, _)| *local > body.arg_count())
            .filter_map(|(local, place)| {
                let lhs = Place::from(local);
                if self.is_memory(&lhs) { None } else { Some((self.dest_tag(&lhs)?, place?)) }
            })
            .collect()
    }

    /// With footprints (for `loop_forget`): the ghost locals that hold the targets of each loop
    /// modifies clause (`binding_capture`, `loop_targets`), for the bindings that the loop contract
    /// pass matched with their loops (`AliasingPass::loop_bindings`). A binding whose targets the
    /// checks cannot name gets none: its loop's head forgets every stored tag.
    fn prepare_loop_targets(&mut self, body: &mut MutableBody) {
        if !self.fp.enabled || !self.pass.watched {
            return;
        }
        for (binding, register_fn) in &self.pass.loop_bindings {
            let rvalues: Vec<Rvalue> = body
                .blocks()
                .iter()
                .flat_map(|block| &block.statements)
                .filter_map(|stmt| match &stmt.kind {
                    StatementKind::Assign(lhs, rvalue)
                        if lhs.projection.is_empty() && lhs.local == *binding =>
                    {
                        Some(rvalue.clone())
                    }
                    _ => None,
                })
                .collect();
            let [rvalue] = rvalues.as_slice() else { continue };
            let pointer = |operand: &Operand| match operand {
                Operand::Copy(place) | Operand::Move(place)
                    if place
                        .ty(body.locals())
                        .is_ok_and(|ty| ty.kind().builtin_deref(true).is_some()) =>
                {
                    Some(FpTarget::Pointer(place.clone()))
                }
                _ => None,
            };
            let targets: Option<Vec<FpTarget>> = match rvalue {
                Rvalue::Aggregate(_, operands) => operands.iter().map(pointer).collect(),
                Rvalue::Use(operand, _) => pointer(operand).map(|target| vec![target]),
                Rvalue::Ref(_, _, place) | Rvalue::AddressOf(_, place) => {
                    Some(vec![FpTarget::Address(place.clone())])
                }
                _ => None,
            };
            let Some(targets) = targets else { continue };
            let span = body.blocks()[0].terminator.source_info.span;
            let byte_ptr = Ty::new_ptr(Ty::unsigned_ty(UintTy::U8), Mutability::Not);
            let capture: Vec<(Local, FpTarget)> = targets
                .into_iter()
                .map(|target| (body.new_local(byte_ptr, span, Mutability::Mut), target))
                .collect();
            self.loop_targets
                .entry(*register_fn)
                .or_default()
                .extend(capture.iter().map(|(ghost, _)| *ghost));
            self.binding_capture.insert(*binding, capture);
        }
    }

    /// What the head of the loop whose latch calls `func` forgets of the tags stored in memory, if
    /// the body has a loop modifies clause (without one, the head forgets what the loop's roots
    /// name, see `Instrumenter::run`). CBMC havocs the loop's write set there. Without a clause of
    /// its own (or one the checks cannot match with the loop) that is what CBMC infers, and the
    /// head forgets every tag (`ForgetAll`). With one, it is the clause's targets and the locals
    /// the loop contract transformation adds, and the loop's contract fails any other write in the
    /// loop: the head forgets the tags stored in the targets' objects and in the locals in memory
    /// that the loop assigns. Only with footprints (`-Z aliasing-footprints`).
    ///
    /// That holds for the memory that existed where the loop started. Memory that an iteration
    /// allocates is in no write set: CBMC neither havocs it at the head nor fails the loop's
    /// writes to it, so the tags that an earlier iteration stored there would survive the head,
    /// although the iteration that the head stands for stored others. CBMC's loop contracts
    /// reject allocation in a loop today ("dynamic allocation is allowed"); the head of a loop
    /// that may allocate (`Reach::allocates` of the calls in `in_loop`) forgets every tag all the
    /// same.
    fn loop_forget(
        &self,
        body: &MutableBody,
        func: &Operand,
        written: &HashSet<Local>,
        pointed_to: &HashSet<Local>,
        blocks: &[rustc_public::mir::BasicBlock],
        in_loop: &HashSet<usize>,
    ) -> Vec<Action> {
        let ghosts = fn_def(body, func)
            .and_then(|(def, args)| Instance::resolve(def, &args).ok())
            .and_then(|register_fn| self.loop_targets.get(&register_fn));
        let Some(ghosts) = ghosts else { return vec![Action::ForgetAll] };
        if in_loop.iter().any(|bb| self.callee_reach(body, &blocks[*bb]).allocates) {
            return vec![Action::ForgetAll];
        }
        let mut locals: Vec<Local> = written
            .iter()
            .copied()
            .filter(|local| pointed_to.contains(local) || self.in_memory.contains(local))
            .collect();
        locals.sort();
        ghosts
            .iter()
            .map(|ghost| Action::ForgetTags { ptr: Operand::Copy(Place::from(*ghost)) })
            .chain(locals.into_iter().map(|local| Action::ForgetLocal { local }))
            .collect()
    }

    /// With footprints (`-Z aliasing-footprints`, with the watched-tag monitor): the pointers that
    /// the loop with head `head` carries from one iteration to the next, those at the paths of the
    /// locals it assigns (`written`, not through a dereference) that are live at the head; and the
    /// pointers it does not assign that are live there, whose relations to the carried ones the
    /// loop keeps (`LoopCarried`). `None` if it carries none, or if the checks cannot follow one:
    /// the loop then keeps the head of a loop without carried pointers, where every pointer it
    /// assigns gets the unknown tag, which fails closed. A pointer wrongly taken for live gets
    /// checks it may fail; one wrongly taken for dead keeps the unknown tag.
    fn loop_carried(
        &self,
        body: &mut MutableBody,
        blocks: &[rustc_public::mir::BasicBlock],
        head: usize,
        written: &HashSet<Local>,
        entries: &[usize],
        pointed_to: &HashSet<Local>,
    ) -> Option<LoopCarried> {
        if !self.fp.enabled || !self.pass.watched {
            return None;
        }
        // The blocks that enter the loop record its starting state before their terminators
        // (`Action::LoopEntry`), which must not change it.
        if entries.iter().any(|pred| {
            !matches!(
                blocks[*pred].terminator.kind,
                TerminatorKind::Goto { .. } | TerminatorKind::SwitchInt { .. }
            )
        }) {
            return None;
        }
        let live = live_at_block_entry(blocks, head);
        let mut paths: Vec<(&PathKey, &Local)> = self.tags.iter().collect();
        paths.sort();
        let mut carried = vec![];
        let mut fixed = vec![];
        for ((local, path), tag_local) in paths {
            if !live.contains(local)
                || pointed_to.contains(local)
                || self.in_memory.contains(local)
                || self.spec_locals.contains(local)
                || self.modifies_bindings.contains(local)
            {
                continue;
            }
            let ty = body.locals()[*local].ty;
            // The pointer's place, outside enum variants and `Box`es (whose pointer the checks
            // retag as the `Box`'s).
            let place = self
                .path_place(*local, ty, path)
                .filter(|(_, guard)| guard.is_empty())
                .map(|(place, _)| place)
                .filter(|place| !place_in_box(body, place))
                .filter(|place| {
                    place.ty(body.locals()).is_ok_and(|ty| ty.kind().builtin_deref(true).is_some())
                });
            if written.contains(local) {
                let place = place?;
                let ptr_ty = place.ty(body.locals()).ok()?;
                let is_write = self.carried_may_write(blocks, body, *local, ptr_ty);
                carried.push((*tag_local, place, is_write));
            } else {
                fixed.push((*tag_local, place));
            }
        }
        if carried.is_empty() {
            return None;
        }
        let n = carried.len() + fixed.len();
        let c = carried.len();
        let pairs: Vec<(usize, usize, bool)> = (0..n)
            .flat_map(|a| (0..n).map(move |b| (a, b)))
            .filter(|(a, b)| a != b && (*a < c || *b < c))
            .map(|(a, b)| (a, b, a < c && b < c))
            .collect();
        if pairs.len() > MAX_LOOP_RELATIONS {
            return None;
        }
        let span = body.blocks()[head].terminator.source_info.span;
        let u8_ty = Ty::unsigned_ty(UintTy::U8);
        let entry_keys = (0..n).map(|_| body.new_local(u8_ty, span, Mutability::Mut)).collect();
        let rels = pairs
            .into_iter()
            .map(|(a, b, with_w)| {
                (a, b, with_w, body.new_local(Ty::bool_ty(), span, Mutability::Mut))
            })
            .collect();
        Some(LoopCarried { carried, fixed, entry_keys, rels })
    }

    /// Whether the program may write through the carried pointer of type `ptr_ty` in `local`, or
    /// through a pointer derived from it (`usable_wr` rather than `usable_rd`): a mutable
    /// reference or raw pointer, a shared reference to a type with interior mutability, or a
    /// raw `*const` pointer from which the body derives one that may write (`derived_locals`,
    /// over every statement of the body). A write taken for a read could make the head assume
    /// too little, and report undefined behavior the program does not have.
    fn carried_may_write(
        &self,
        blocks: &[rustc_public::mir::BasicBlock],
        body: &MutableBody,
        local: Local,
        ptr_ty: Ty,
    ) -> bool {
        match ptr_ty.kind().rigid() {
            Some(RigidTy::Ref(_, pointee, Mutability::Not)) => !self.is_freeze(*pointee),
            Some(RigidTy::RawPtr(_, Mutability::Not)) => derived_locals(blocks, local)
                .into_iter()
                .any(|derived| self.holds_mut_pointer(body.locals()[derived].ty)),
            _ => true,
        }
    }

    /// Whether a value of type `ty` may hold a pointer through which the program may write: a
    /// mutable reference or raw pointer, at any path the checks list (or any, if they cannot list
    /// them all).
    fn holds_mut_pointer(&self, ty: Ty) -> bool {
        match ty.kind().rigid() {
            Some(RigidTy::Ref(_, _, Mutability::Mut) | RigidTy::RawPtr(_, Mutability::Mut)) => true,
            Some(RigidTy::Ref(..) | RigidTy::RawPtr(..)) => false,
            _ => {
                !self.flat_paths_complete(ty)
                    || self.flat_paths(ty).iter().any(|path| {
                        match self
                            .path_place(0, ty, path)
                            .and_then(|(place, _)| place.projection.last().cloned())
                        {
                            Some(ProjectionElem::Field(_, field_ty)) => {
                                field_ty.kind().builtin_deref(true).is_none()
                                    || self.holds_mut_pointer(field_ty)
                            }
                            _ => true,
                        }
                    })
            }
        }
    }

    /// The tag locals that may hold `EXPOSED_TAG`, the tag of a pointer created from an
    /// integer: a least fixpoint over every definition of each tag local in `work` and at the
    /// function's entry, regardless of order. A retag's result (`NewBorrow`) never is; a constant
    /// is if it is `EXPOSED_TAG`; a copy is if its source is; a tag the callee returned
    /// (`TakeRets`), the caller passed for an argument the entry does not retag (raw pointers),
    /// or memory holds (`Load`) may be. The watched-tag monitor tests for that tag only where
    /// this says it may be (`may_wild`); elsewhere `EXPOSED_TAG` is an unknown tag to it, so a
    /// mistake here makes an access fail closed, never decides it.
    fn exposed_tag_locals(
        &self,
        body: &MutableBody,
        work: &[(SourceInstruction, Vec<Action>, Vec<Action>)],
        entry_retags: &[(Place, Guard, RetagKind, Local, Local)],
    ) -> HashSet<Local> {
        // For each tag local, its definitions: `Ok(source)` a copy of another tag local,
        // `Err(true)` a tag that may be `EXPOSED_TAG`, `Err(false)` one that cannot.
        let mut defs: HashMap<Local, Vec<Result<Local, bool>>> = HashMap::new();
        let value = |tag: &TagValue| match tag {
            TagValue::Const(c) => Err(*c == EXPOSED_TAG),
            TagValue::Local(local) => Ok(*local),
            TagValue::Load(_) => Err(true),
        };
        for (_, before, after) in work {
            for action in before.iter().chain(after.iter()) {
                match action {
                    Action::NewBorrow { tag_local, .. } => {
                        defs.entry(*tag_local).or_default().push(Err(false))
                    }
                    Action::SetTag { tag_local, value: tag } => {
                        defs.entry(*tag_local).or_default().push(value(tag))
                    }
                    Action::SetTags { assignments } => {
                        for (tag_local, tag) in assignments {
                            defs.entry(*tag_local).or_default().push(value(tag));
                        }
                    }
                    Action::TakeRets { targets, .. } => {
                        for (_, tag_local) in targets {
                            defs.entry(*tag_local).or_default().push(Err(true));
                        }
                    }
                    // The head's havoc of a carried tag: a tag of the allocation's own tree, or
                    // another allocation's.
                    Action::FpLoop { at: FpLoopAt::Head, carried, .. } => {
                        for (tag_local, ..) in &carried.carried {
                            defs.entry(*tag_local).or_default().push(Err(false));
                        }
                    }
                    _ => {}
                }
            }
        }
        // The function's entry: the arguments' tag locals get the caller's tags, then the
        // references and `Box`es among them are retagged; an unguarded retag replaces the
        // caller's tag, which only the retag itself reads (`entry_parents`). The other tag
        // locals get the unknown tag.
        let retagged: HashSet<Local> = entry_retags
            .iter()
            .filter(|(_, guard, ..)| guard.is_empty())
            .map(|(.., tag_local, _)| *tag_local)
            .collect();
        for ((local, _), tag_local) in &self.tags {
            let entry = if *local >= 1 && *local <= body.arg_count() {
                !retagged.contains(tag_local)
            } else {
                false
            };
            defs.entry(*tag_local).or_default().push(Err(entry));
        }
        for (.., tag_local, protector) in entry_retags {
            defs.entry(*tag_local).or_default().push(Err(false));
            defs.entry(*protector).or_default().push(Ok(*tag_local));
        }
        let mut exposed: HashSet<Local> = HashSet::new();
        loop {
            let mut changed = false;
            for (tag_local, sources) in &defs {
                if !exposed.contains(tag_local)
                    && sources.iter().any(|source| match source {
                        Err(maybe) => *maybe,
                        Ok(local) => exposed.contains(local),
                    })
                {
                    exposed.insert(*tag_local);
                    changed = true;
                }
            }
            if !changed {
                break exposed;
            }
        }
    }

    /// Whether `tag` may be `EXPOSED_TAG` (`exposed_tag_locals`), passed to the watched-tag
    /// monitor's accesses and retags as a constant: where it is false, the monitor never tests
    /// the tag for it, so symbolic execution does not run its accesses through pointers created
    /// from integers for every symbolic tag once such a pointer exists.
    fn may_wild(&self, tag: &TagValue) -> bool {
        match tag {
            TagValue::Const(c) => *c == EXPOSED_TAG,
            TagValue::Local(local) => {
                self.entry_parents.contains(local)
                    || self.may_exposed.as_ref().is_none_or(|exposed| exposed.contains(local))
            }
            TagValue::Load(_) => true,
        }
    }

    /// The hint `may_wild` as an operand, appended to the arguments of the watched-tag
    /// monitor's models (the tag-table monitor's take none).
    fn push_wild_hint(&self, args: &mut Vec<Operand>, tag: &TagValue, span: Span) {
        if self.pass.watched {
            args.push(bool_operand(self.may_wild(tag), span));
        }
    }

    /// A key of the signature of the function item or function pointer type `ty` (never 0), with
    /// which a call through a function pointer names its callee next to the address it calls
    /// (`CallKey::Addr`), and the callee itself next to its own address (`own_sig`). It is a
    /// constant on both sides, so that symbolic execution compares an address only when the
    /// keys match, and with the address of the function the call reached. The caller lists
    /// the tags of the pointers in the arguments in the order of its function pointer type
    /// (`flat_paths` of each argument), and the callee reads them in the order of its own
    /// signature. A function pointer can be called at another type than its function's if the
    /// two are ABI-compatible (a transmuted pointer), and the two can then list their pointers
    /// differently: Miri accepts `*mut T` for `MaybeUninit<*mut T>`, in which the checks track
    /// no pointer, and any type with a pointer's ABI, such as `fn()`, for a reference. The key
    /// holds, for each parameter and the result, normalized and with lifetimes erased, its
    /// number of tracked pointers and its shape (`abi_shape`), and the ABI and whether the
    /// function is variadic. Equal keys therefore mean that each slot holds the tag of the
    /// pointer the callee receives in it, and a call at a type with another layout names no
    /// function: the callee's pointers get the unknown tag. The key leaves out whether the
    /// function is `unsafe`: a safe function coerces to an `unsafe fn` pointer.
    fn fn_sig_key(&self, ty: Ty) -> u64 {
        let tcx = self.tcx;
        let sig = rustc_internal::internal(tcx, ty).fn_sig(tcx);
        let sig = tcx.instantiate_bound_regions_with_erased(sig);
        let sig =
            tcx.normalize_erasing_regions(TypingEnv::fully_monomorphized(), Unnormalized::new(sig));
        let mut hasher = DefaultHasher::new();
        format!("{:?}", sig.abi()).hash(&mut hasher);
        sig.c_variadic().hash(&mut hasher);
        sig.inputs_and_output.len().hash(&mut hasher);
        for ty in sig.inputs_and_output {
            self.flat_paths(rustc_internal::stable(ty)).len().hash(&mut hasher);
            abi_shape(tcx, ty, &mut hasher);
        }
        hasher.finish().max(1)
    }

    /// The key of the instrumented function's signature (`fn_sig_key`), if a function pointer
    /// can point to it (`own_fn_ptr_target`), or 0: with its address (`own_addr`), how calls
    /// through function pointers name it.
    fn own_sig(&self) -> u64 {
        if let Some((_, fn_ptr_ty)) = self.own_closure_fn_ptr {
            return self.fn_sig_key(fn_ptr_ty);
        }
        self.own_fn_ptr_target.map_or(0, |instance| self.fn_sig_key(instance.ty()))
    }

    /// The address of the instrumented function as an integer, if a function pointer can point
    /// to it (`own_fn_ptr_target`), or 0: with the key of its signature (`own_sig`), how calls
    /// through function pointers name it.
    fn own_addr(
        &self,
        body: &mut MutableBody,
        source: &mut SourceInstruction,
        position: InsertPosition,
        span: Span,
    ) -> Operand {
        if let Some((closure_ty, fn_ptr_ty)) = self.own_closure_fn_ptr
            && let TyKind::RigidTy(RigidTy::Closure(def, args)) = closure_ty.kind()
        {
            // The address a coercion of the closure (a value without captures) gives.
            let closure = body.insert_assignment(
                Rvalue::Aggregate(AggregateKind::Closure(def, args), vec![]),
                source,
                position,
            );
            let fn_ptr = body.insert_assignment(
                Rvalue::Cast(
                    CastKind::PointerCoercion(PointerCoercion::ClosureFnPointer(Safety::Safe)),
                    Operand::Move(Place::from(closure)),
                    fn_ptr_ty,
                ),
                source,
                position,
            );
            let addr = body.insert_assignment(
                Rvalue::Cast(
                    CastKind::Transmute,
                    Operand::Copy(Place::from(fn_ptr)),
                    Ty::unsigned_ty(UintTy::U64),
                ),
                source,
                position,
            );
            return Operand::Copy(Place::from(addr));
        }
        let Some(instance) = self.own_fn_ptr_target else {
            return body.new_uint_operand(0, UintTy::U64, span);
        };
        let fn_item = instance.ty();
        let Some(sig) = fn_item.kind().fn_sig() else {
            return body.new_uint_operand(0, UintTy::U64, span);
        };
        let safety = sig.value.safety;
        let fn_ptr_ty = Ty::from_rigid_kind(RigidTy::FnPtr(sig));
        let item = Operand::Constant(ConstOperand {
            span,
            user_ty: None,
            const_: MirConst::try_new_zero_sized(fn_item).unwrap(),
        });
        let fn_ptr = body.insert_assignment(
            Rvalue::Cast(
                CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(safety)),
                item,
                fn_ptr_ty,
            ),
            source,
            position,
        );
        let addr = body.insert_assignment(
            Rvalue::Cast(
                CastKind::Transmute,
                Operand::Copy(Place::from(fn_ptr)),
                Ty::unsigned_ty(UintTy::U64),
            ),
            source,
            position,
        );
        Operand::Copy(Place::from(addr))
    }

    /// A new ghost local for the state where a loop starts (see `Action::LoopEntry`).
    fn new_snapshot(&self, body: &mut MutableBody) -> Local {
        let entry = self.model(KaniModel::AliasingLoopEntry, vec![]);
        let sig = entry.ty().kind().fn_sig().unwrap().skip_binder();
        let state = sig.inputs()[0].kind().builtin_deref(true).unwrap().ty;
        let span = body.blocks()[0].terminator.source_info.span;
        body.new_local(state, span, Mutability::Mut)
    }

    /// The function that evaluates the loop invariant `closure`,
    /// `<{closure} as Fn<()>>::call`, if the `Fn` trait and its method are found.
    fn invariant_fn(&self, body: &MutableBody, closure: Local, span: Span) -> Option<Operand> {
        let closure_ty = body.locals()[closure].ty;
        let fn_trait = self.tcx.lang_items().fn_trait()?;
        let call = self.tcx.associated_item_def_ids(fn_trait).first()?;
        let call = FnDef(rustc_internal::stable(*call));
        let unit = Ty::new_tuple(&[]);
        let generics =
            GenericArgs(vec![GenericArgKind::Type(closure_ty), GenericArgKind::Type(unit)]);
        let fn_ty = Ty::from_rigid_kind(RigidTy::FnDef(call, generics));
        Some(Operand::Constant(ConstOperand {
            span,
            user_ty: None,
            const_: MirConst::try_new_zero_sized(fn_ty)
                .expect("function item types are zero-sized"),
        }))
    }

    /// Evaluate the loop invariant `closure` with `func` (`invariant_fn`:
    /// `<{closure} as Fn<()>>::call(&closure, ())`) at `source`, into a new boolean local.
    fn call_invariant(
        &self,
        body: &mut MutableBody,
        closure: Local,
        func: Operand,
        source: &mut SourceInstruction,
        position: InsertPosition,
        span: Span,
    ) -> Local {
        let closure_ty = body.locals()[closure].ty;
        let unit = Ty::new_tuple(&[]);
        let region = Region { kind: RegionKind::ReErased };
        let env = body.new_local(
            Ty::new_ref(region.clone(), closure_ty, Mutability::Not),
            span,
            Mutability::Not,
        );
        body.assign_to(
            Place::from(env),
            Rvalue::Ref(region, BorrowKind::Shared, Place::from(closure)),
            source,
            position,
        );
        let no_args = body.new_local(unit, span, Mutability::Not);
        body.assign_to(
            Place::from(no_args),
            Rvalue::Aggregate(AggregateKind::Tuple, vec![]),
            source,
            position,
        );
        let holds = body.new_local(Ty::bool_ty(), span, Mutability::Not);
        let next = body.blocks().len();
        let terminator = Terminator {
            kind: TerminatorKind::Call {
                func,
                args: vec![Operand::Move(Place::from(env)), Operand::Move(Place::from(no_args))],
                destination: Place::from(holds),
                target: Some(next),
                unwind: UnwindAction::Terminate,
            },
            source_info: SourceInfo { span, scope: 0 },
        };
        body.insert_terminator(source, position, terminator);
        holds
    }

    fn model(&self, model: KaniModel, tys: Vec<Ty>) -> Instance {
        let def = self.pass.kani_functions[&KaniFunction::Model(model)];
        let args = GenericArgs(tys.into_iter().map(GenericArgKind::Type).collect());
        Instance::resolve(def, &args).unwrap()
    }

    fn is_sized(&self, ty: Ty) -> bool {
        rustc_internal::internal(self.tcx, ty).is_sized(self.tcx, TypingEnv::fully_monomorphized())
    }

    fn is_unpin(&self, ty: Ty) -> bool {
        let internal = rustc_internal::internal(self.tcx, ty);
        let typing_env = TypingEnv::fully_monomorphized();
        internal.is_unpin(self.tcx, typing_env) && internal.is_unsafe_unpin(self.tcx, typing_env)
    }

    fn is_freeze(&self, ty: Ty) -> bool {
        rustc_internal::internal(self.tcx, ty).is_freeze(self.tcx, TypingEnv::fully_monomorphized())
    }

    /// Whether `ty` is a `Box` with the global allocator: `Box<T>`, or `Box<T, A>` where `A` is
    /// the `global_alloc_ty` lang item (`alloc::alloc::Global`). Miri retags only these `Box`es
    /// (`tb_retag_ptr_value` and `sb_retag_ptr_value` test rustc's `Ty::is_box_global`, used
    /// here too).
    fn is_box_global(&self, ty: Ty) -> bool {
        rustc_internal::internal(self.tcx, ty).is_box_global(self.tcx)
    }

    fn needs_drop(&self, ty: Ty) -> bool {
        rustc_internal::internal(self.tcx, ty)
            .needs_drop(self.tcx, TypingEnv::fully_monomorphized())
    }

    /// Whether dropping a value of `ty` in place may run code outside the standard library
    /// (`core`, `alloc`, `std`) that gets a pointer into the value (`drop_may_run_user_code`).
    fn drop_may_run_user_code(&self, ty: Ty) -> bool {
        let internal = rustc_internal::internal(self.tcx, ty);
        drop_may_run_user_code(self.tcx, internal, &mut HashSet::new())
    }

    /// For each block of `blocks`, the locals that a drop which may run code outside the standard
    /// library (`drop_may_run_user_code`) may have leaked a pointer to where the block starts:
    /// those dropped in place by such a drop on some path to it since their storage last began.
    /// Such code gets a `&mut` to the place and may keep a pointer derived from it, which a later
    /// write of the local through its root disables, as Miri's does: the direct accesses of these
    /// locals are checked there (`place_tag`). A forward analysis whose facts only grow and join
    /// by union; `StorageLive` and `StorageDead` end the facts of their local, whose next storage
    /// is a new allocation.
    fn drop_reached_at_blocks(
        &self,
        body: &MutableBody,
        blocks: &[rustc_public::mir::BasicBlock],
    ) -> Vec<HashSet<Local>> {
        let gens: Vec<Option<Local>> = blocks
            .iter()
            .map(|block| match &block.terminator.kind {
                TerminatorKind::Drop { place, .. }
                    if !has_deref(place)
                        && self.drop_may_run_user_code(place.ty(body.locals()).unwrap()) =>
                {
                    Some(place.local)
                }
                _ => None,
            })
            .collect();
        let mut entry: Vec<HashSet<Local>> = vec![HashSet::new(); blocks.len()];
        if blocks.is_empty() || gens.iter().all(Option::is_none) {
            return entry;
        }
        let mut visited = vec![false; blocks.len()];
        visited[0] = true;
        let mut work = vec![0];
        while let Some(bb) = work.pop() {
            let mut reached = entry[bb].clone();
            for stmt in &blocks[bb].statements {
                if let StatementKind::StorageLive(local) | StatementKind::StorageDead(local) =
                    &stmt.kind
                {
                    reached.remove(local);
                }
            }
            reached.extend(gens[bb]);
            for succ in blocks[bb].terminator.successors() {
                let len = entry[succ].len();
                entry[succ].extend(reached.iter().copied());
                if entry[succ].len() != len || !visited[succ] {
                    visited[succ] = true;
                    work.push(succ);
                }
            }
        }
        entry
    }
}

/// The offset and size of the tag of an enum of type `ty`, and its untagged variant if a niche
/// encodes the tag; `None` if values of `ty` store no tag.
fn enum_tag_bytes(ty: Ty) -> Option<(u64, u64, Option<rustc_public::ty::VariantIdx>)> {
    let shape = ty.layout().ok()?.shape();
    let VariantsShape::Multiple { tag, tag_encoding, tag_field, .. } = &shape.variants else {
        return None;
    };
    let FieldsShape::Arbitrary { offsets } = &shape.fields else { return None };
    let offset = offsets.get(*tag_field)?.bytes() as u64;
    let primitive = match tag {
        Scalar::Initialized { value, .. } | Scalar::Union { value } => *value,
    };
    // A `bool` tag (a niche in a `bool`) is one byte: `Primitive::size` gives it one bit.
    let size = primitive_size(primitive, &MachineInfo::target()).bytes() as u64;
    let untagged = match tag_encoding {
        TagEncoding::Direct => None,
        TagEncoding::Niche { untagged_variant, .. } => Some(*untagged_variant),
    };
    Some((offset, size, untagged))
}

/// The size of a value of type `ty` that the aggregate `kind` builds from `operands`, and the
/// offset and size of the field each operand initializes, in operand order (as Miri's
/// `write_aggregate` projects them); `None` if the layout does not give them.
fn aggregate_fields(
    ty: Ty,
    kind: &AggregateKind,
    operands: &[Operand],
    locals: &[rustc_public::mir::LocalDecl],
) -> Option<(u64, Vec<(u64, u64)>)> {
    let shape = ty.layout().ok()?.shape();
    let sizes = operands
        .iter()
        .map(|operand| Some(operand.ty(locals).ok()?.layout().ok()?.shape().size.bytes() as u64))
        .collect::<Option<Vec<_>>>()?;
    let count = operands.len();
    let offsets: Vec<u64> = match (kind, &shape.fields, &shape.variants) {
        // A union's one operand initializes the active field, at offset 0.
        (AggregateKind::Adt(_, _, _, _, Some(_)), FieldsShape::Union(_), _) => vec![0; count],
        (AggregateKind::Array(_), FieldsShape::Array { stride, count: len }, _)
            if *len == count as u64 =>
        {
            (0..count as u64).map(|index| index * stride.bytes() as u64).collect()
        }
        // An enum with several variants: the offsets of the variant's fields.
        (
            AggregateKind::Adt(_, variant, _, _, None),
            _,
            VariantsShape::Multiple { variants, .. },
        ) => variants.get(variant.to_index())?.offsets.iter().map(|o| o.bytes() as u64).collect(),
        (
            AggregateKind::Adt(_, variant, _, _, None),
            FieldsShape::Arbitrary { offsets },
            VariantsShape::Single { index },
        ) if index == variant => offsets.iter().map(|o| o.bytes() as u64).collect(),
        (
            AggregateKind::Tuple | AggregateKind::Closure(..) | AggregateKind::CoroutineClosure(..),
            FieldsShape::Arbitrary { offsets },
            VariantsShape::Single { .. },
        ) => offsets.iter().map(|o| o.bytes() as u64).collect(),
        // A coroutine's operands are its upvars, its first fields; the tag follows them.
        (AggregateKind::Coroutine(..), FieldsShape::Arbitrary { offsets }, _)
            if offsets.len() >= count =>
        {
            offsets[..count].iter().map(|o| o.bytes() as u64).collect()
        }
        _ => return None,
    };
    if offsets.len() != count {
        return None;
    }
    let size = shape.size.bytes() as u64;
    let fields: Vec<_> = offsets.into_iter().zip(sizes).collect();
    fields.iter().all(|(offset, field_size)| offset + field_size <= size).then_some((size, fields))
}

/// The path key of `place`, if it is a local or a field of one, reached without dereferencing.
fn path_key(place: &Place) -> Option<PathKey> {
    let path = place
        .projection
        .iter()
        .map(|elem| match elem {
            ProjectionElem::Field(index, _) => Some(PathElem::Field(*index)),
            ProjectionElem::Downcast(variant) => Some(PathElem::Downcast(variant.to_index())),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some((place.local, path))
}

/// The operand of an aggregate that holds the pointer at `path` of its value.
fn aggregate_operand<'o>(
    kind: &AggregateKind,
    operands: &'o [Operand],
    path: &[PathElem],
) -> Option<&'o Operand> {
    let rest = match (kind, path) {
        (AggregateKind::Adt(def, variant, ..), [PathElem::Downcast(v), rest @ ..])
            if def.kind() == AdtKind::Enum && variant.to_index() == *v =>
        {
            rest
        }
        (AggregateKind::Adt(def, ..), rest) if def.kind() == AdtKind::Struct => rest,
        (AggregateKind::Tuple | AggregateKind::Closure(..), rest) => rest,
        (AggregateKind::Array(_), [PathElem::Index(index), ..]) => return operands.get(*index),
        _ => return None,
    };
    let [PathElem::Field(index), ..] = rest else { return None };
    operands.get(*index)
}

/// Whether Miri writes the value of `rvalue` with a typed copy validated under the default retag
/// mode, which retags the references and `Box`es with the global allocator it holds. The mode is
/// `RetagMode::Default` outside the scopes of `Use`, `&`, `&raw` and argument passing
/// (`borrow_tracker/mod.rs`), so besides a copy with a retag (`Use(_, WithRetag::Yes)`) this is
/// the case of an aggregate (`write_aggregate` validates the destination), a repeat
/// (`write_repeat`), a transmute or subtyping cast (`copy_op_allow_transmute`), an unsizing cast
/// (`unsize_into`, then validation of the destination) and a reborrow rvalue (`copy_op`). A raw
/// pointer built from its parts holds no reference.
fn default_mode_retags(rvalue: &Rvalue) -> bool {
    match rvalue {
        Rvalue::Use(_, rustc_public::mir::WithRetag::Yes) => true,
        Rvalue::Aggregate(kind, _) => !matches!(kind, AggregateKind::RawPtr(..)),
        Rvalue::Repeat(..) | Rvalue::Reborrow(..) => true,
        Rvalue::Cast(
            CastKind::Transmute
            | CastKind::Subtype
            | CastKind::PointerCoercion(PointerCoercion::Unsize),
            ..,
        ) => true,
        _ => false,
    }
}

/// Fail as unsupported, in the enum variants of each of `guards`, for the retags of a copy that
/// the checks cannot perform (see `copy_retag_paths`), once the value is in its place. An empty
/// guard holds in every variant, so one check for it covers the others.
fn untracked_copy_retags(guards: Vec<Guard>, msg: &str, after: &mut Vec<Action>) {
    let mut unique: Vec<Guard> = vec![];
    for guard in guards {
        if guard.is_empty() {
            unique = vec![vec![]];
            break;
        }
        if !unique.contains(&guard) {
            unique.push(guard);
        }
    }
    for guard in unique {
        after.push(Action::UnsupportedIf { guard, msg: msg.to_string() });
    }
}

/// The block of an instrumented instruction.
fn source_block(source: &SourceInstruction) -> usize {
    match source {
        SourceInstruction::Statement { bb, .. } | SourceInstruction::Terminator { bb } => *bb,
    }
}

/// The roots of a loop (`Action::LoopRoots`), from the instrumentation of its instructions. Each
/// tag that an access, a reborrow or a call of the loop uses is resolved through the tags that the
/// loop defines (by reborrows, copies and calls) to tags that the loop does not change, or to the
/// locals it accesses directly. A tag created from an integer has no known root, and neither has
/// one loaded from memory, unless it is stored in a local's own memory, outside enum variants and
/// at no index given by a local, which the loop does not change directly (`mutated`, see
/// `mutated_locals`): e.g. the tag of a `&mut self` that a loop invariant borrows. An index local
/// can hold another value where the loop starts than in its iterations (one from an earlier run of
/// the loop, or none), so that the pointer saved there would name another object. That place keeps
/// the pointer and the tag it holds where the loop starts, which the head loads, unless something
/// writes it through a pointer. Through a written root, the head forgets the object (see below),
/// and then every stored tag (`aliasing_loop_kept`), as the loop may have stored there a pointer
/// into an object that it did not forget. Through a pointer the loop loads from memory, which no
/// root names, CBMC's check of the loop's inferred write set fails the run, and with a modifies
/// clause the head forgets the objects of its targets, the only ones the loop may write
/// (`Instrumenter::run`).
/// A function that the loop runs (`callees`, see `Instrumenter::callee_reach`) may also access
/// global allocations directly, through their root tags, whether or not it is passed pointers: each
/// one it names is then a root object, and the root tag is a root if it may reach mutable memory it
/// does not name or load a pointer from memory. An access through the root tag of an allocation the
/// loop does not name (a constant passed to a call, such as a string literal) makes the root tag a
/// root too. Each root is a write root if the loop may write through it: a write, a deallocation,
/// or a call or a drop (whose callee may write through what it is passed, `Reach::writes_args`)
/// through one of its descendants, or, for the root objects of globals, a callee that may write
/// memory (`Reach::writes`), and for the root tag, a callee that may write through a pointer it did
/// not get from what the loop passes (`Reach::writes_unknown`), or, for both, a write through a
/// pointer a call returned. Reborrows and the other accesses only read. In a loop that runs code
/// which may write through a pointer it loads, each pointer the loop stores in memory is a write
/// use too: that code may load the pointer and write through it. The write roots also give the tags
/// that a write of the loop may be local to (see `aliasing_loop_root_tag`). `aliasing_loop_latch`
/// checks the result where each iteration ends.
///
/// A reference made only to be passed to a call has the tag of the pointer it is made through,
/// with no reborrow of its own (`through`, by tag local, see `pass_through_reborrows`): its uses
/// are those of a reborrow of the place it is made through. A reference to a local (such as the
/// closure that the body of a loop becomes when its invariant uses `prev` or `on_entry`, which
/// each iteration calls) then names the local's object, not the root tag of every allocation.
///
/// In the modifies wrapper of a function's contract, which runs the function's body in its proof,
/// the body reaches an argument through the reference to it that the wrapper's environment holds
/// (`arg_captures`, see `whole_argument_captures`), a shared one or, for an argument of
/// reference type that the body writes through, a unique one: the argument's local belongs to
/// the enclosing frame, which does not run while the wrapper does. A tag loaded from it through
/// that reference is a root as one loaded from the argument's own local is in the function itself:
/// no code of the wrapper writes the local (`capture_writes`, which leaves out the fields through
/// which code may), a write through any other pointer to it is a write root that names the
/// local's object, whose stored tags the head then forgets (or a write through an unknown tag,
/// after which it forgets every stored tag), and the check where each iteration ends covers the
/// rest. A mutable capture (an argument the body assigns) is no such field, and a tag loaded
/// through it keeps the unknown roots. A pointer that the body loads from the argument through
/// the reference, without a cast or an offset (`ArgCaptures::loads`), is the argument's own
/// pointer with the value the head reads: a use of its pointee is an exact use of the root (see
/// below), as a use through the argument's local is in the function itself.
///
/// The tag of a pointer that the loop carries (`carried`, with footprints) is also a root
/// with the value the head gives it: a use in an iteration may see that value, or one the
/// iteration defined (the other pointers the loop assigns have the unknown tag at the head). With
/// `loads_kept` (a loop with a modifies clause, whose head forgets only the tags stored in the
/// clause's targets), a tag loaded from a place that the loop does not move (no local of it is
/// in `written`) is a root with the value loaded at the head: memory outside the targets keeps
/// its tags through the iteration, and where it does not, the latch check fails.
///
/// Each tag root comes with a pointer that has the tag where the head evaluates it, if one is
/// known (`root_ptrs`, by tag local; the place itself for a loaded tag): a tag belongs to one
/// allocation, so if that pointer does not point into the tracked object, no access through the
/// tag or its descendants reaches the tracked byte, and the root adds nothing
/// (`aliasing_loop_root_ptr`). Without it, a write through a raw pointer to one local made every
/// tag of another local loose at the head. A reference's root adds nothing either where the
/// tracked byte is outside its pointee (`aliasing_loop_root_range`): accesses there through its
/// descendants, which Tree Borrows allows, fail the latch check, and two disjoint halves of one
/// array, written in one loop, keep each other's slots. So does a raw pointer's root if every use
/// of it is exact: an access to a place inside the pointee, through the pointer itself or through
/// reborrows of such places. A use through a pointer that a copy (but a load of an argument's
/// pointer in the modifies wrapper, above), a cast, an offset or a call derives from it, a drop of
/// a place (whose glue gets a mutable reference to it, through which a
/// `Drop` implementation may reach past it), or a use without a place (a call's argument, a copy
/// of a number of values, a deallocation, a store), may reach other bytes of the allocation, and
/// the root counts for the whole object, as before: a loop that writes `*p.add(i)` would
/// otherwise fail the latch check. A tag root whose uses are all exact counts, for a reference or a
/// raw pointer, only at the parts of the pointee they are at, when those are known (`RootParts`:
/// a field, or an element at a constant index into an array, such as `x[0]`); the head then
/// keeps the slots' permissions at the other bytes, which accesses through the root's
/// descendants reach only by failing the latch check.
/// A pointer the loop carries is the exception: it may point elsewhere in later iterations than
/// where the roots are evaluated.
#[allow(clippy::too_many_arguments)]
fn loop_roots<'w>(
    instructions: impl Iterator<Item = (&'w SourceInstruction, &'w Vec<Action>, &'w Vec<Action>)>,
    callees: Reach,
    call_writes: &HashMap<usize, bool>,
    carried: &HashSet<Local>,
    loads_kept: Option<&HashSet<Local>>,
    root_ptrs: &HashMap<Local, Place>,
    through: &HashMap<Local, Place>,
    raw_places: &HashMap<Local, Place>,
    mutated: &HashSet<Local>,
    parts: &RootParts,
    arg_captures: &ArgCaptures,
) -> (Action, Action) {
    enum Def {
        Tag(TagValue, Option<Place>),
        Call(Vec<TagValue>),
    }
    let instructions: Vec<_> = instructions.collect();
    let mut defs: HashMap<Local, Vec<Def>> = HashMap::new();
    // Each use: the tag, the place accessed through it (if any), and whether it may write.
    let mut uses: Vec<(TagValue, Option<Place>, bool, bool)> = vec![];
    // Whether the loop may write through a pointer that a call returned, which may point into a
    // global the callee names.
    let mut calls_write = false;
    // The tags of the pointers that the loop stores in memory.
    let mut stores: Vec<TagValue> = vec![];
    for (source, before, after) in &instructions {
        let actions: Vec<&Action> = before.iter().chain(after.iter()).collect();
        let call_tags: Vec<TagValue> = actions
            .iter()
            .filter_map(|action| match action {
                Action::PushCall { tags, .. } => Some(tags.clone()),
                _ => None,
            })
            .flatten()
            .collect();
        for action in actions {
            match action {
                Action::Access { place, tag, is_write, .. }
                | Action::AccessBytes { place, tag, is_write, .. } => {
                    uses.push((tag.clone(), Some(place.clone()), *is_write, true));
                }
                Action::ReadOutsideCells { place, tag, .. } => {
                    uses.push((tag.clone(), Some(place.clone()), false, true));
                }
                Action::AccessCount { tag, is_write, .. } => {
                    uses.push((tag.clone(), None, *is_write, false));
                }
                Action::AccessStrlen { tag, .. } => uses.push((tag.clone(), None, false, false)),
                Action::Dealloc { tag, .. } => uses.push((tag.clone(), None, true, false)),
                Action::NewBorrow { tag_local, place, parent, .. } => {
                    uses.push((parent.clone(), Some(place.clone()), false, true));
                    defs.entry(*tag_local)
                        .or_default()
                        .push(Def::Tag(parent.clone(), Some(place.clone())));
                }
                // The drop's glue gets a mutable reference to the place, through which it may
                // reach bytes past it, as a callee may through what it is passed: not exact.
                Action::DropRetag { place, parent, .. } => {
                    uses.push((parent.clone(), Some(place.clone()), true, false));
                }
                // A callee may write through what it is passed, unless its scan shows that it
                // writes through none of it (`Reach::writes_args`): what else it writes, through
                // what it loads or names, the root tag stands for (below).
                Action::PushCall { tags, .. } => {
                    let is_write = callees.all
                        || call_writes.get(&source_block(source)).copied().unwrap_or(true);
                    uses.extend(tags.iter().map(|tag| (tag.clone(), None, is_write, false)));
                }
                // A reference passed through to a call has the tag of the pointer it is created
                // through (`through`, see `pass_through_reborrows`): its uses are those of a
                // reborrow of that place. Without the place, the root tag of a local the
                // reference points into would be a root that names no object. So does a raw
                // borrow of a local's own memory (`&raw mut z`), which has the root tag of its
                // allocation (`raw_places`): without the place, a write through the pointer would
                // make the root tag a write root that every tag may see.
                // So does a pointer loaded from an argument through the modifies wrapper's
                // reference to it (`capture_load`): its uses are those of the argument's pointer.
                Action::SetTag { tag_local, value } => {
                    let place = through
                        .get(tag_local)
                        .or_else(|| raw_places.get(tag_local))
                        .cloned()
                        .or_else(|| capture_load(*tag_local, value, root_ptrs, arg_captures));
                    defs.entry(*tag_local).or_default().push(Def::Tag(value.clone(), place));
                }
                Action::SetTags { assignments } => {
                    for (tag_local, value) in assignments {
                        defs.entry(*tag_local).or_default().push(Def::Tag(value.clone(), None));
                    }
                }
                Action::TakeRets { targets, .. } => {
                    for (_, tag_local) in targets {
                        defs.entry(*tag_local).or_default().push(Def::Call(call_tags.clone()));
                    }
                }
                Action::StoreTag { tag, .. } => stores.push(tag.clone()),
                _ => {}
            }
        }
    }
    // The tag roots, with whether the loop may write through them and whether every use of them
    // is exact: an access to a place inside the pointee of the root's pointer, through the
    // pointer itself or through reborrows of such places (see `Action::LoopRoots`).
    // The tag roots, with the parts of the pointee their uses are at (`RootParts`), if known.
    let mut tags: Vec<(TagValue, bool, bool, Option<Vec<RootPart>>)> = vec![];
    let mut objects: Vec<(Place, bool)> = vec![];
    let mut all = false;
    // Whether the loop may write through a pointer whose tag is unknown, into an object the
    // roots cannot name.
    let mut unknown_write = false;
    // The tag locals resolved, by whether the use was a write, whether it was a store and whether
    // it was exact: a tag first reached by a read is resolved again when reached by a write, one
    // first reached by a store again when reached by an access, and one first reached by exact
    // uses again when reached by another.
    let mut seen: HashSet<(Local, bool, bool, bool)> = HashSet::new();
    // Each item: the tag, the place accessed through it, whether the use may write, whether it is
    // a store, and whether it is exact. An access to a place is exact, and so is a reborrow of it,
    // whose pointee is inside its parent's; a drop's retag is not, nor are copies, casts, offsets,
    // calls and the uses without a place.
    let mut work: Vec<(TagValue, Option<Place>, bool, bool, bool)> = uses
        .into_iter()
        .map(|(tag, place, is_write, exact)| (tag, place, is_write, false, exact))
        .collect();
    // In a loop that runs code which may write through a pointer it loads (`Reach::writes_unknown`:
    // a drop's glue, say, or code the scan cannot read), a pointer that the loop stores in memory
    // may be loaded and written through by that code, after a copy that moves the pointer's tag
    // (`mem::swap`, `ptr::copy_nonoverlapping` of one element) or not. The head forgets the tags
    // stored in the objects the loop may write (`Action::ForgetObjects`, or every stored tag), so
    // such code reaches the tracked byte through a pointer stored in one of them only if the
    // pointer was stored in the iteration: by the loop, whose store is then a write use, or by a
    // callee, from what it is passed, names, loads or allocates. A pointer stored before the loop
    // in another object keeps its tag, and the check where each iteration ends covers what the
    // roots miss through it. Code that only reads through what it loads needs no write use: the
    // root tag stands for its reads (below).
    if callees.all || callees.writes_unknown {
        work.extend(stores.into_iter().map(|tag| (tag, None, true, true, false)));
    }
    while let Some((tag, place, is_write, stored, exact)) = work.pop() {
        match tag {
            TagValue::Const(UNKNOWN_TAG) => unknown_write |= is_write,
            // A tag that a store copies from memory was stored in the iteration, by a store that
            // is a use of its own or by a callee, or the head forgot it, or the loop does not write
            // the object it was stored in (see above).
            TagValue::Load(_) if stored => {}
            TagValue::Const(ROOT_TAG) => match place {
                // A direct access to a local, through the root tag of its allocation.
                Some(place)
                    if !place.projection.iter().any(|e| matches!(e, ProjectionElem::Deref)) =>
                {
                    let object = Place::from(place.local);
                    match objects.iter_mut().find(|(known, _)| *known == object) {
                        Some((_, write)) => *write |= is_write,
                        None => objects.push((object, is_write)),
                    }
                }
                // An access through the root tag of an allocation that the loop does not name: a
                // constant that a call is passed (a static, a promoted constant, a string
                // literal), or a place behind a pointer to a static. Accesses through the root tag
                // and its descendants: the root tag is a root, a write root for a write.
                _ => root_tag_use(&mut tags, is_write),
            },
            // The tag stored in a local's own memory, outside enum variants and at no index given
            // by a local, which the loop does not change directly (see above); the same through
            // the shared reference to a whole argument that a contract's modifies wrapper captures
            // (`arg_captures`); and, with `loads_kept`, one loaded from a place that the loop does
            // not move.
            TagValue::Load(ptr)
                if (!mutated.contains(&ptr.local)
                    && !ptr.projection.iter().any(|e| {
                        matches!(
                            e,
                            ProjectionElem::Deref
                                | ProjectionElem::Downcast(_)
                                | ProjectionElem::Index(_)
                        )
                    }))
                    || through_arg_capture(&ptr, arg_captures, mutated).is_some()
                    || loads_kept.is_some_and(|written| {
                        !written.contains(&ptr.local)
                            && !ptr.projection.iter().any(|elem| {
                                matches!(elem, ProjectionElem::Index(index) if written.contains(index))
                            })
                    }) =>
            {
                // Through an argument's capture, the place as the environment names it, which the
                // head can evaluate (a copy of the capture may hold no value there yet).
                let ptr = through_arg_capture(&ptr, arg_captures, mutated).unwrap_or(ptr);
                let tag = TagValue::Load(ptr);
                match tags.iter_mut().find(|(known, ..)| *known == tag) {
                    Some((_, write, all_exact, _)) => {
                        *write |= is_write;
                        *all_exact &= exact;
                    }
                    None => tags.push((tag, is_write, exact, None)),
                }
            }
            TagValue::Const(_) | TagValue::Load(_) => all = true,
            TagValue::Local(local) => match defs.get(&local) {
                None => {
                    // The part of the pointee this use is at, if it is exact.
                    let part = place
                        .as_ref()
                        .filter(|_| exact)
                        .zip(root_ptrs.get(&local))
                        .and_then(|(place, ptr)| parts.part(place, ptr))
                        .map(|projection| RootPart { projection, is_write });
                    match tags.iter_mut().find(|(known, ..)| *known == TagValue::Local(local)) {
                        Some((_, write, all_exact, known_parts)) => {
                            *write |= is_write;
                            *all_exact &= exact;
                            *known_parts = match (known_parts.take(), part) {
                                (Some(mut known), Some(part)) => {
                                    match known.iter_mut().find(|k| k.projection == part.projection)
                                    {
                                        Some(k) => k.is_write |= part.is_write,
                                        None => known.push(part),
                                    }
                                    Some(known)
                                }
                                _ => None,
                            };
                        }
                        None => tags.push((
                            TagValue::Local(local),
                            is_write,
                            exact,
                            part.map(|part| vec![part]),
                        )),
                    }
                }
                Some(local_defs) => {
                    if carried.contains(&local) {
                        // A carried pointer's uses are no exact ones (see `Action::LoopRoots`).
                        match tags.iter_mut().find(|(known, ..)| *known == TagValue::Local(local)) {
                            Some((_, write, all_exact, known_parts)) => {
                                *write |= is_write;
                                *all_exact = false;
                                *known_parts = None;
                            }
                            None => tags.push((TagValue::Local(local), is_write, false, None)),
                        }
                    }
                    if seen.insert((local, is_write, stored, exact)) {
                        for def in local_defs {
                            match def {
                                Def::Tag(value, place) => work.push((
                                    value.clone(),
                                    place.clone(),
                                    is_write,
                                    stored,
                                    exact && place.is_some(),
                                )),
                                Def::Call(call_tags) => {
                                    calls_write |= is_write;
                                    work.extend(
                                        call_tags.iter().map(|tag| {
                                            (tag.clone(), None, is_write, stored, false)
                                        }),
                                    );
                                }
                            }
                        }
                    }
                }
            },
        }
    }
    // The callees reach memory through what the loop passes them (the uses of calls above), the
    // globals they name (root objects, written if a callee may write memory or the loop writes
    // through a pointer a call returned, which may point into one of them), and, if they may
    // reach memory the scan cannot name or load a pointer from memory (whose tag need not descend
    // from what the loop passes), the root tag. A call returns a pointer derived from its
    // arguments (`Def::Call`), a pointer into a global it names, or one into memory the scan
    // cannot name or loaded from memory: only then can the loop's write through it be foreign to
    // the arguments' roots. The globals are write roots if a callee may write memory or the loop
    // writes through a pointer a call returned, and the root tag if a callee may write through a
    // pointer it did not get from what the loop passes (`Reach::writes_unknown`: one it loads,
    // which makes the root tag a root, `Reach::loads`) or the loop writes through a pointer a
    // call returned; otherwise they only read through them, which disables no tag. A callee's writes through what the
    // loop passes it are write uses of those pointers (above), and its writes to its own frame
    // reach nothing the loop accesses later.
    let globals_write = callees.all || callees.writes || calls_write;
    let root_write = callees.all || callees.writes_unknown || calls_write;
    if callees.all || callees.loads {
        root_tag_use(&mut tags, root_write);
    }
    let globals: Vec<MirConst> =
        callees.globals.into_iter().map(|(_, constant)| constant).collect();
    let tags: Vec<LoopRootTag> = tags
        .into_iter()
        .map(|(tag, is_write, exact, parts)| {
            let ptr = match &tag {
                TagValue::Local(local) => root_ptrs.get(local).cloned(),
                TagValue::Load(place) => Some(place.clone()),
                TagValue::Const(_) => None,
            };
            // A part with no projection is the whole pointee: the parts then add nothing.
            let parts = parts.filter(|parts| {
                exact && ptr.is_some() && parts.iter().all(|part| !part.projection.is_empty())
            });
            (tag, is_write, ptr, exact, parts)
        })
        .collect();
    // CBMC havocs what the loop may write where it registers the contract, and the shadow
    // memory that holds the stored tags keeps them: the head forgets the tags stored in each
    // object the loop may write, which are the objects of the write roots and the locals in
    // memory that the loop changes directly (`Instrumenter::run` adds them), if the roots name
    // them all (`Action::ForgetObjects`). A tag root names the object its pointer points into
    // where the loop starts (`Instrumenter::run` saves it there), as does a written tag stored in
    // memory, if the head does not forget the object that holds it (`kept`, see above); with
    // `all`, the root tag as a write root (memory the callees reach without naming it), a written
    // tag root without a pointer, or a write through an unknown tag, the head forgets every
    // stored tag.
    let named = !all
        && !unknown_write
        && tags.iter().all(|(tag, is_write, ptr, ..)| {
            !is_write || (matches!(tag, TagValue::Local(_) | TagValue::Load(_)) && ptr.is_some())
        });
    let forget = if named {
        Action::ForgetObjects {
            ptrs: tags
                .iter()
                .filter(|(_, is_write, ..)| *is_write)
                .filter_map(|(_, _, ptr, ..)| ptr.clone())
                .collect(),
            objects: objects
                .iter()
                .filter(|(_, is_write)| *is_write)
                .map(|(place, _)| place.clone())
                .collect(),
            globals: if globals_write { globals.clone() } else { vec![] },
            kept: tags
                .iter()
                .filter_map(|(tag, is_write, ..)| match tag {
                    TagValue::Load(place) if *is_write => Some(place.clone()),
                    _ => None,
                })
                .collect(),
        }
    } else {
        Action::ForgetAll
    };
    let mut carried: Vec<Local> = carried.iter().copied().collect();
    carried.sort();
    (Action::LoopRoots { all, tags, objects, globals, globals_write, carried }, forget)
}

/// For `loop_roots`: if `tag_local` is the tag of a local that copies a pointer from an argument
/// through the modifies wrapper's reference to it (`ArgCaptures::loads`, by the pointer that has
/// the tag, `root_ptrs`), and `value`, the tag the copy gives it, is the one loaded from that same
/// place: the pointee of the argument's pointer, as the environment names it. The local then
/// holds the argument's pointer, with its tag, and points where it does at the loop's head, where
/// the root is evaluated: no code of the wrapper writes the argument (`capture_writes`).
fn capture_load(
    tag_local: Local,
    value: &TagValue,
    root_ptrs: &HashMap<Local, Place>,
    captures: &ArgCaptures,
) -> Option<Place> {
    let ptr = root_ptrs.get(&tag_local).filter(|ptr| ptr.projection.is_empty())?;
    let loaded = captures.loads.get(&ptr.local)?;
    let TagValue::Load(place) = value else { return None };
    if through_arg_capture(place, captures, &HashSet::new()).as_ref() != Some(loaded) {
        return None;
    }
    let mut pointee = loaded.clone();
    pointee.projection.push(ProjectionElem::Deref);
    Some(pointee)
}

/// A use of the root tag by a loop (`loop_roots`): the root tag is a root, written if any of its
/// uses may write, and never exact.
fn root_tag_use(tags: &mut Vec<(TagValue, bool, bool, Option<Vec<RootPart>>)>, is_write: bool) {
    match tags.iter_mut().find(|(known, ..)| *known == TagValue::Const(ROOT_TAG)) {
        Some((_, write, all_exact, parts)) => {
            *write |= is_write;
            *all_exact = false;
            *parts = None;
        }
        None => tags.push((TagValue::Const(ROOT_TAG), is_write, false, None)),
    }
}

/// What `loop_roots` needs to give a root the parts of its pointee its uses are at: the types of
/// the body's locals, and the locals that every definition gives one constant `usize` (the indices
/// rustc's MIR builds for `x[0]`: `_i = const 0_usize`, then `(*x)[_i]`).
struct RootParts<'b> {
    locals: &'b [rustc_public::mir::LocalDecl],
    indices: &'b HashMap<Local, u64>,
}

impl RootParts<'_> {
    /// The part of the pointee of the root pointer `ptr` that `place`, an exact use of the root,
    /// is in: the projections after the pointer's dereference, up to the first one that is not a
    /// field or an index by a constant (`indices`) into an array, each such index as a constant
    /// one, so that the head can build the part's place without the index local. `None` if
    /// `place` does not go through `ptr`.
    fn part(&self, place: &Place, ptr: &Place) -> Option<Vec<ProjectionElem>> {
        let base = ptr.projection.len();
        if place.local != ptr.local
            || place.projection.len() <= base
            || place.projection[..base] != ptr.projection[..]
            || place.projection[base] != ProjectionElem::Deref
        {
            return None;
        }
        let mut prefix = Place { local: ptr.local, projection: place.projection[..=base].to_vec() };
        let mut part = vec![];
        for elem in &place.projection[base + 1..] {
            let ty = prefix.ty(self.locals).ok()?;
            let next = match elem {
                ProjectionElem::Field(..) => elem.clone(),
                ProjectionElem::Index(index) => {
                    let Some(&offset) = self.indices.get(index) else { break };
                    let TyKind::RigidTy(RigidTy::Array(_, len)) = ty.kind() else { break };
                    let Ok(len) = len.eval_target_usize() else { break };
                    if offset >= len {
                        break;
                    }
                    ProjectionElem::ConstantIndex { offset, min_length: len, from_end: false }
                }
                _ => break,
            };
            prefix.projection.push(next.clone());
            part.push(next);
        }
        Some(part)
    }
}

/// Whether the intrinsic `name` returns a value it reads through a pointer it is passed: the
/// loads, and the atomic operations, which return the old value (fences take no pointer).
fn loads_through_pointer(name: &str) -> bool {
    matches!(name, "read_via_copy" | "volatile_load" | "unaligned_volatile_load")
        || name.starts_with("atomic_")
}

/// If the intrinsic `name` copies values between memory through the pointers it is passed
/// (`ptr::copy`, volatile copies, the swap behind `mem::swap`, which writes through both), the
/// positions of its destinations among its arguments: it loads the values it copies, a pointer
/// among them if their type may hold one, and stores them through its destinations.
fn copy_destinations(name: &str) -> Option<&'static [usize]> {
    match name {
        "copy" | "copy_nonoverlapping" => Some(&[1]),
        "volatile_copy_memory" | "volatile_copy_nonoverlapping_memory" => Some(&[0]),
        "typed_swap_nonoverlapping" => Some(&[0, 1]),
        _ => None,
    }
}

/// Whether the values that a pointer of type `ty` points to may hold a pointer (`true` if `ty`
/// is not a pointer).
fn pointee_may_hold_pointers(ty: Ty) -> bool {
    match ty.kind().rigid() {
        Some(RigidTy::RawPtr(pointee, _)) | Some(RigidTy::Ref(_, pointee, _)) => {
            !holds_no_pointers(*pointee, 0)
        }
        _ => true,
    }
}

/// The intrinsics that are passed pointers but write no memory: they compute with pointers or
/// read through them (`Reach::writes`).
const NON_WRITING_INTRINSICS: &[&str] = &[
    "aggregate_raw_ptr",
    "align_of_val",
    "arith_offset",
    "assume",
    "atomic_load",
    "black_box",
    "compare_bytes",
    "discriminant_value",
    "offset",
    "ptr_guaranteed_cmp",
    "ptr_mask",
    "ptr_metadata",
    "ptr_offset_from",
    "ptr_offset_from_unsigned",
    "raw_eq",
    "read_via_copy",
    "size_of_val",
    "transmute",
    "transmute_unchecked",
    "unaligned_volatile_load",
    "volatile_load",
];

/// The most bodies `callee_reach` reads before it gives up (and answers `Reach::everything`).
const MAX_SCANNED_BODIES: usize = 256;

/// What the functions that a loop runs may access beyond their arguments, before they return
/// (`callee_reach`).
#[derive(Clone, Default)]
struct Reach {
    /// Mutable memory that the checks cannot name: through a static that may hold pointers, a
    /// thread-local, a pointer created from an integer, or a function they cannot resolve. The
    /// root tag is then a root of the loop.
    all: bool,
    /// The global allocations (statics, constants) that they access directly, each with a
    /// constant pointer to its start (from a callee's body). Each is then a root object of the
    /// loop.
    globals: Vec<(AllocId, MirConst)>,
    /// Whether they may write memory other than their own frames' locals: they write through a
    /// pointer that is not the address of one of those locals, free memory, call an intrinsic
    /// that writes through what it is passed, or run what the scan cannot read (`all`).
    /// Otherwise their accesses through the root tag only read, which disables no tag, so the
    /// global allocations are not write roots of the loop.
    writes: bool,
    /// Whether they may write through a pointer that is neither derived, without a load, from
    /// what the loop passes them nor the address of one of their own locals: one loaded from
    /// memory, a constant (a global), one made from an integer or by a transmute, one a call
    /// returned, or one the scan cannot follow. The root tag, when it is a root of the loop
    /// (`all` or `loads`, see `loop_roots`), is then a write root: a pointer they load from
    /// memory sets `loads`.
    writes_unknown: bool,
    /// For one call (empty once merged): whether the callee may write through each of its
    /// arguments, through a pointer derived from it without a load (`ReachScan`). The pointers
    /// the loop passes to the call are then write uses of the loop.
    writes_args: Vec<bool>,
    /// For one call (empty once merged): whether the callee may copy values that may hold
    /// pointers into memory reached through each of its arguments, through a pointer derived
    /// from it without a load (`Scan::copy_into`). A caller that passes the address of one of
    /// its own locals there, or a pointer the scan cannot follow, may then use a copied pointer
    /// without a load that the scan sees, so the copy loads it for that caller (`loads`).
    copies_into_args: Vec<bool>,
    /// Whether they may allocate memory: call the allocator, or run what the scan cannot read
    /// (`all`).
    allocates: bool,
    /// Whether they may load a value that may hold a pointer from memory, through a dereference,
    /// an intrinsic that loads (`loads_through_pointer`), or a copy between memory
    /// (`copy_nonoverlapping` and the intrinsics of `copy_destinations`) into their own frames or
    /// through a pointer the scan cannot follow (`Scan::copy_into`): they may access through it
    /// or return it, and its tag need not descend from what the loop passes. A copy into memory
    /// that the loop passes them leaves the pointers there, and whatever uses them loads them
    /// again: the loop itself, or a callee by a dereference. The root tag is then a root of
    /// a loop that calls them (`loop_roots`); the loads of a drop's glue do not count
    /// (`Instrumenter::callee_reach`): what the glue loads, the loop stored (`Reach::runs`), or
    /// the loop does not write.
    loads: bool,
    /// Whether they run code whose accesses the loop's own instrumentation does not list: a
    /// function or a drop's glue with a body to read, or one the scan cannot read (`all`). The
    /// tags of the pointers that the loop stores in memory are then write uses of the loop
    /// (`loop_roots`).
    runs: bool,
}

impl Reach {
    fn everything() -> Reach {
        Reach {
            all: true,
            globals: vec![],
            writes: true,
            writes_unknown: true,
            writes_args: vec![],
            copies_into_args: vec![],
            allocates: true,
            loads: true,
            runs: true,
        }
    }

    /// Whether a call with this reach may write through what it is passed.
    fn writes_through_args(&self) -> bool {
        self.all || self.writes_unknown || self.writes_args.iter().any(|w| *w)
    }

    fn merge(&mut self, other: Reach) {
        self.all |= other.all;
        self.writes |= other.writes;
        self.writes_unknown |= other.writes_unknown;
        self.allocates |= other.allocates;
        self.loads |= other.loads;
        self.runs |= other.runs;
        for (id, constant) in other.globals {
            if !self.globals.iter().any(|(known, _)| *known == id) {
                self.globals.push((id, constant));
            }
        }
    }
}

/// Where the value of a pointer in a function's body may come from (`ReachScan`).
#[derive(Clone, Copy, Default, PartialEq)]
struct Origins {
    /// Bit `i`: derived, without a load, from the function's argument `i`.
    args: u64,
    /// The address of one of the function's own locals (its frame).
    own: bool,
    /// Anything else (see `Reach::writes_unknown`).
    unknown: bool,
    /// With `own`, for the destinations of copies only (`Scan::copy_into`): bit `i`, the address
    /// of the function's local `i`; `locals_any`, of a local past the bits.
    locals: u128,
    locals_any: bool,
}

impl Origins {
    const UNKNOWN: Origins =
        Origins { args: 0, own: false, unknown: true, locals: 0, locals_any: false };

    /// Add `other`; whether that changed anything.
    fn join(&mut self, other: Origins) -> bool {
        let before = *self;
        self.args |= other.args;
        self.own |= other.own;
        self.unknown |= other.unknown;
        self.locals |= other.locals;
        self.locals_any |= other.locals_any;
        *self != before
    }
}

/// What running `start` may access that its arguments do not reach, before it returns: the
/// global allocations it names, and whether it may reach mutable memory it does not name
/// (`Reach`), and through which of its arguments it may write. It reads the blocks of `start`'s
/// body from which the body can return, and the bodies of the functions those blocks call or
/// drop, as rustc gives them, up to `MAX_SCANNED_BODIES`, and answers `everything` beyond (and
/// for recursion). A path that never returns (a panic) ends the execution before the loop runs
/// again, so what it accesses does not matter for the loop's roots. Constants that only point to
/// immutable memory (string literals, promoted constants, functions, vtables) and that it does
/// not name lead to nothing a later access depends on. It chooses the roots of loops with
/// contracts (`loop_roots`), which `aliasing_loop_latch` checks where each iteration ends: a
/// wrong answer (a stub, say) makes a loop inconclusive, never verified. It also chooses the
/// objects whose stored tags the head forgets (`Action::ForgetObjects`), which the latch does
/// not check, so every write it lists as through an argument or a frame's own locals must be
/// one: see `ReachScan`. With `frames`, a write to a function's own frame through a pointer
/// counts as one through an unknown pointer: the tag-table monitor needs that (its check where
/// an iteration ends sees the tags of the callees' locals, one object across calls, change).
fn callee_reach(tcx: TyCtxt, start: Instance, frames: bool) -> Reach {
    ReachScan {
        tcx,
        memo: HashMap::new(),
        returns_memo: HashMap::new(),
        active: HashSet::new(),
        bodies: 0,
        frames,
    }
    .summary(start)
}

/// The scan behind `callee_reach`: a summary per function, with what it may write through each
/// of its arguments. In each body, the origins of every local's value (`Origins`), over all its
/// assignments (a local whose address the body takes may change through pointers: its value is
/// `unknown`), give the pointer each write goes through: one dereference of a local's value is
/// that value's origins, more than one goes through a loaded pointer (`unknown`), and so does a
/// pointer with no known origin. A write through a pointer derived from argument `i` is a write
/// through that argument; through the address of the function's own local, a write to its own
/// frame, which no later access can reach (a local's storage is dead once its function
/// returns); through anything else, `Reach::writes_unknown`. A call of a function maps its
/// summary's writes through arguments onto the origins of the operands passed (a spread tuple's
/// elements onto the tuple); an intrinsic that writes, a deallocation and a drop's glue write
/// through what they are passed.
struct ReachScan<'tcx> {
    tcx: TyCtxt<'tcx>,
    memo: HashMap<Instance, Reach>,
    /// Where the pointer each function returns may come from (`ReachScan::returns`).
    returns_memo: HashMap<Instance, Option<Origins>>,
    /// The functions being scanned: a recursive call answers `everything`.
    active: HashSet<Instance>,
    bodies: usize,
    /// Writes to a function's own frame count as writes through unknown pointers (`callee_reach`).
    frames: bool,
}

impl ReachScan<'_> {
    fn summary(&mut self, instance: Instance) -> Reach {
        if let Some(known) = self.memo.get(&instance) {
            return known.clone();
        }
        if !self.active.insert(instance) {
            return Reach::everything();
        }
        self.bodies += 1;
        let reach = if self.bodies > MAX_SCANNED_BODIES {
            Reach::everything()
        } else {
            self.scan(instance)
        };
        self.active.remove(&instance);
        self.memo.insert(instance, reach.clone());
        reach
    }

    /// Where the pointer that `instance` returns may come from, from its body alone (`None`: from
    /// anywhere): derived, without a load, from some of its arguments, which a caller maps onto
    /// what it passes them, for the destinations of its copies only (`Scan::copy_into`). Kani's
    /// functions, and a body that returns a pointer it loads, makes, gets from a call (other than
    /// pointer arithmetic, `intrinsic_call_returns`) or takes from its own frame, give `None`.
    fn returns(&mut self, instance: Instance) -> Option<Origins> {
        if let Some(known) = self.returns_memo.get(&instance) {
            return *known;
        }
        let value = if KaniFunction::try_from(instance).is_ok()
            || instance.is_foreign_item()
            || !matches!(instance.kind, InstanceKind::Item | InstanceKind::Shim)
        {
            None
        } else {
            body_without_tail_calls(self.tcx, instance)
                .map(|body| body_origins(&body, &intrinsic_call_returns(&body))[0])
                .filter(|returned| !returned.unknown && !returned.own)
        };
        self.returns_memo.insert(instance, value);
        value
    }

    fn scan(&mut self, instance: Instance) -> Reach {
        // Kani's hooks and intrinsics are implemented by Kani (their accesses, if any, are
        // instrumented at the call); its models are ordinary code, and `kani::any` runs
        // `Arbitrary` impls.
        match KaniFunction::try_from(instance) {
            Ok(KaniFunction::Hook(_)) => return Reach::default(),
            Ok(KaniFunction::Intrinsic(intrinsic))
                if intrinsic != KaniIntrinsic::AutomaticHarness =>
            {
                return Reach::default();
            }
            _ => {}
        }
        if instance.is_foreign_item() {
            // The allocator, which the checks model (`__rust_alloc` and friends): a deallocation
            // or a reallocation frees memory through its first argument.
            if let Some(name) = rust_alloc_fn(instance) {
                let frees = matches!(name, "__rust_dealloc" | "__rust_realloc");
                return Reach {
                    allocates: matches!(
                        name,
                        "__rust_alloc" | "__rust_alloc_zeroed" | "__rust_realloc"
                    ),
                    writes: frees,
                    writes_args: vec![frees],
                    ..Reach::default()
                };
            }
            return Reach::everything();
        }
        // An intrinsic is scanned only where Kani runs its fallback body (`intrinsic_fallback`).
        let fallback = matches!(instance.kind, InstanceKind::Intrinsic)
            && !crate::intrinsics::uses_kani_model(&instance);
        if !matches!(instance.kind, InstanceKind::Item | InstanceKind::Shim) && !fallback {
            return Reach::everything();
        }
        // A body that rustc_public cannot convert (an explicit tail call) is one the scan cannot
        // read; codegen reports the tail call.
        let Some(body) = body_without_tail_calls(self.tcx, instance) else {
            return Reach::everything();
        };
        let origins = body_origins(&body, &[]);
        // For the destinations of copies only (`Scan::copy_into`): the pointer a call returns
        // may come from what the body passes it (`ReachScan::returns`).
        let intrinsic_returns = intrinsic_call_returns(&body);
        let call_returns: Vec<Option<Origins>> = body
            .blocks
            .iter()
            .zip(intrinsic_returns)
            .map(|(block, intrinsic)| match &block.terminator.kind {
                TerminatorKind::Call { func, .. } => {
                    match func.ty(body.locals()).ok().and_then(|ty| ty.kind().rigid().cloned()) {
                        Some(RigidTy::FnDef(def, args)) if def.as_intrinsic().is_none() => {
                            Instance::resolve(def, &args)
                                .ok()
                                .and_then(|callee| self.returns(callee))
                        }
                        _ => intrinsic,
                    }
                }
                _ => None,
            })
            .collect();
        let copy_origins = body_origins(&body, &call_returns);
        let read_locals = locals_read_by_value(&body);
        let mut visit = Scan {
            reach: Reach {
                runs: true,
                writes_args: vec![false; body.arg_locals().len()],
                copies_into_args: vec![false; body.arg_locals().len()],
                ..Reach::default()
            },
            locals: body.locals().to_vec(),
            origins: &origins,
            copy_origins: &copy_origins,
            read_locals,
            frames: self.frames,
        };
        let returns = returning_blocks(&body);
        for (bb, block) in body.blocks.iter().enumerate() {
            if !returns[bb] {
                continue;
            }
            visit.visit_basic_block(block);
            match &block.terminator.kind {
                TerminatorKind::Call { func, args: call_args, destination, .. } => {
                    // A call that returns its value through a pointer writes it.
                    if has_deref(destination) {
                        visit.write_to(destination);
                    }
                    let holds_pointers = |arg: &Operand| {
                        arg.ty(body.locals()).map_or(true, |ty| !holds_no_pointers(ty, 0))
                    };
                    let passes_pointers = call_args.iter().any(holds_pointers);
                    let Some(RigidTy::FnDef(def, args)) =
                        func.ty(body.locals()).ok().and_then(|ty| ty.kind().rigid().cloned())
                    else {
                        return Reach::everything();
                    };
                    // Intrinsics that Kani models are generated by the backend, and their accesses
                    // instrumented at the call. One that is passed a pointer may write through
                    // it, unless it only reads or computes with pointers. One that Kani does not
                    // model runs its fallback body, which is scanned as a function's below.
                    let fallback = match def.as_intrinsic() {
                        Some(_) => match intrinsic_fallback(def, &args) {
                            Some(fallback) => fallback,
                            None => return Reach::everything(),
                        },
                        None => None,
                    };
                    if let Some(intrinsic) = def.as_intrinsic()
                        && fallback.is_none()
                    {
                        let name = intrinsic.fn_name();
                        if passes_pointers && !NON_WRITING_INTRINSICS.contains(&name.as_str()) {
                            for arg in call_args.iter().filter(|arg| holds_pointers(arg)) {
                                visit.write_through(operand_origins(&origins, arg));
                            }
                        }
                        // One that reads a value through a pointer it is passed (`ptr::read`'s
                        // `read_via_copy`, volatile and atomic loads and exchanges) loads a
                        // pointer from memory if the value may hold one (`Reach::loads`).
                        if passes_pointers
                            && loads_through_pointer(&name)
                            && destination
                                .ty(body.locals())
                                .map_or(true, |ty| !holds_no_pointers(ty, 0))
                        {
                            visit.reach.loads = true;
                        }
                        // One that copies between memory loads what it copies, which may hold
                        // pointers if the copied type may, and stores it through its
                        // destinations (`Scan::copy_into`).
                        if let Some(destinations) = copy_destinations(&name)
                            && call_args.first().is_some_and(|arg| {
                                arg.ty(body.locals()).map_or(true, pointee_may_hold_pointers)
                            })
                        {
                            for i in destinations {
                                let dst = call_args.get(*i).map_or(Origins::UNKNOWN, |arg| {
                                    operand_origins(&copy_origins, arg)
                                });
                                visit.copy_into(dst);
                            }
                        }
                        continue;
                    }
                    let Ok(callee) = Instance::resolve(def, &args) else {
                        return Reach::everything();
                    };
                    // Kani's intrinsics are not scanned (see above): those that write through
                    // their pointer arguments (`kani::internal::write_any` and friends) write.
                    if passes_pointers
                        && matches!(
                            KaniFunction::try_from(callee),
                            Ok(KaniFunction::Intrinsic(intrinsic)) if !matches!(
                                intrinsic,
                                KaniIntrinsic::CheckedAlignOf
                                    | KaniIntrinsic::CheckedSizeOf
                                    | KaniIntrinsic::IsInitialized
                                    | KaniIntrinsic::ValidValue
                            )
                        )
                    {
                        for arg in call_args.iter().filter(|arg| holds_pointers(arg)) {
                            visit.write_through(operand_origins(&origins, arg));
                        }
                    }
                    let summary = self.summary(callee);
                    let passed: Vec<Origins> =
                        call_args.iter().map(|arg| operand_origins(&origins, arg)).collect();
                    let passed_copies: Vec<Origins> =
                        call_args.iter().map(|arg| operand_origins(&copy_origins, arg)).collect();
                    visit.apply(summary, &passed, &passed_copies);
                }
                TerminatorKind::Drop { place, .. } => {
                    let Ok(ty) = place.ty(body.locals()) else { return Reach::everything() };
                    let summary = self.summary(Instance::resolve_drop_in_place(ty));
                    // The glue gets a mutable reference to the dropped place.
                    visit.apply(
                        summary,
                        &[place_address_origins(&origins, place)],
                        &[place_address_origins(&copy_origins, place)],
                    );
                }
                TerminatorKind::InlineAsm { .. } => return Reach::everything(),
                _ => {}
            }
            if visit.reach.all {
                return Reach::everything();
            }
        }
        visit.reach
    }
}

/// The visitor of one body for `ReachScan`.
struct Scan<'o> {
    reach: Reach,
    /// The locals of the body being scanned.
    locals: Vec<rustc_public::mir::LocalDecl>,
    origins: &'o [Origins],
    /// The origins for the destinations of copies (`Scan::copy_into`): `origins`, and the
    /// pointers calls return mapped onto what the body passes them (`ReachScan::returns`).
    copy_origins: &'o [Origins],
    /// The body's locals that it reads by value (`locals_read_by_value`).
    read_locals: u128,
    /// See `ReachScan::frames`.
    frames: bool,
}

impl Scan<'_> {
    /// A value that may hold a pointer, read through a dereference: a pointer loaded from
    /// memory, which the callee may access through or return.
    fn loads_pointer(&mut self, place: &Place) {
        if has_deref(place) && place.ty(&self.locals).map_or(true, |ty| !holds_no_pointers(ty, 0)) {
            self.reach.loads = true;
        }
    }

    /// A write (or a deallocation) through a pointer with origins `origins`.
    fn write_through(&mut self, origins: Origins) {
        let known = origins.args != 0 || origins.own;
        if !known || origins.unknown || (origins.own && self.frames) {
            self.reach.writes = true;
            self.reach.writes_unknown = true;
        }
        for (i, written) in self.reach.writes_args.iter_mut().enumerate() {
            if i < 64 && origins.args & (1 << i) != 0 {
                *written = true;
            }
        }
        if origins.args != 0 {
            self.reach.writes = true;
        }
        // Bits of arguments past the 64th are never set (`body_origins` gives them `unknown`).
    }

    /// A copy of values that may hold pointers into memory, through a pointer with origins
    /// `origins`. Into one of the function's own locals that it reads by value, or through a
    /// pointer the scan cannot follow, the function may use a copied pointer without a load that
    /// the scan sees: the copy loads it (`Reach::loads`). Into a local it does not read by value
    /// (the temporary of `ptr::swap`), any use of a copied pointer goes through the local's
    /// address, by a dereference or a copy, which count where they happen. Into memory reached
    /// through an argument, whatever uses a copied pointer loads it from there: the function by a
    /// dereference, or a caller that passed the address of one of its own locals, for which
    /// `apply` counts the copy as a load (`Reach::copies_into_args`).
    fn copy_into(&mut self, origins: Origins) {
        let known = origins.args != 0 || origins.own;
        let read_own = origins.own
            && (origins.locals_any
                || origins.locals == 0
                || origins.locals & self.read_locals != 0);
        if !known || origins.unknown || read_own {
            self.reach.loads = true;
        }
        for (i, copied) in self.reach.copies_into_args.iter_mut().enumerate() {
            if i < 64 && origins.args & (1 << i) != 0 {
                *copied = true;
            }
        }
    }

    /// A write to `place`, which goes through a pointer (it has a dereference).
    fn write_to(&mut self, place: &Place) {
        let origins = place_pointer_origins(self.origins, place);
        self.write_through(origins);
    }

    /// The effects of a callee with summary `summary`, passed operands with origins `passed`
    /// (`passed_copies` for its copies, see `Scan::copy_origins`).
    fn apply(&mut self, summary: Reach, passed: &[Origins], passed_copies: &[Origins]) {
        for (j, written) in summary.writes_args.iter().enumerate() {
            if !*written {
                continue;
            }
            // A spread tuple's elements are the callee's arguments from its position on.
            match passed.get(j).or(passed.last()) {
                Some(origins) => self.write_through(*origins),
                None => self.write_through(Origins::UNKNOWN),
            }
        }
        for (j, copied) in summary.copies_into_args.iter().enumerate() {
            if !*copied {
                continue;
            }
            match passed_copies.get(j).or(passed_copies.last()) {
                Some(origins) => self.copy_into(*origins),
                None => self.copy_into(Origins::UNKNOWN),
            }
        }
        let Reach { all, globals, writes, writes_unknown, allocates, loads, runs, .. } = summary;
        self.reach.merge(Reach {
            all,
            globals,
            writes,
            writes_unknown,
            writes_args: vec![],
            copies_into_args: vec![],
            allocates,
            loads,
            runs,
        });
    }
}

impl MirVisitor for Scan<'_> {
    fn visit_operand(&mut self, operand: &Operand, location: Location) {
        if let Operand::Copy(place) | Operand::Move(place) = operand {
            self.loads_pointer(place);
        }
        self.super_operand(operand, location);
    }
    fn visit_mir_const(&mut self, constant: &MirConst, _: Location) {
        match constant.kind() {
            ConstantKind::Allocated(alloc) => {
                if alloc.provenance.ptrs.is_empty() {
                    return;
                }
                match global_object(constant, alloc) {
                    Some((id, leads_to_mutable)) => {
                        self.reach.merge(Reach {
                            all: leads_to_mutable,
                            globals: vec![(id, constant.clone())],
                            writes: leads_to_mutable,
                            writes_unknown: leads_to_mutable,
                            ..Reach::default()
                        });
                    }
                    None => self.reach.all |= !points_to_immutable(alloc),
                }
            }
            ConstantKind::ZeroSized | ConstantKind::Ty(_) => {}
            ConstantKind::Unevaluated(_) | ConstantKind::Param(_) => self.reach.all = true,
        }
    }
    fn visit_rvalue(&mut self, rvalue: &Rvalue, location: Location) {
        if matches!(
            rvalue,
            Rvalue::ThreadLocalRef(_) | Rvalue::Cast(CastKind::PointerWithExposedProvenance, _, _)
        ) {
            self.reach.all = true;
        }
        if let Rvalue::CopyForDeref(place) = rvalue {
            self.loads_pointer(place);
        }
        self.super_rvalue(rvalue, location);
    }
    fn visit_statement(&mut self, stmt: &Statement, location: Location) {
        // A write through a pointer, which may point to a global allocation. Writes to the
        // callee's own locals (no dereference) cannot.
        match &stmt.kind {
            StatementKind::Assign(place, _) | StatementKind::SetDiscriminant { place, .. }
                if has_deref(place) =>
            {
                self.write_to(place)
            }
            StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(copy)) => {
                // The copy loads what it copies, which may hold pointers, and stores it through
                // `dst` (`Scan::copy_into`).
                if copy.src.ty(&self.locals).map_or(true, pointee_may_hold_pointers) {
                    self.copy_into(operand_origins(self.copy_origins, &copy.dst));
                }
                self.write_through(operand_origins(self.origins, &copy.dst))
            }
            _ => {}
        }
        self.super_statement(stmt, location);
    }
}

/// The origins of the value of every local of `body` (`ReachScan`), over all its assignments: an
/// argument's own value comes from the caller (its bit), a local whose address the body takes
/// may change through pointers (`unknown`), a call's result and an output of inline assembly are
/// `unknown`, and an assignment adds the origins of its value (`rvalue_origins`). With
/// `call_returns` (by block: where the pointer its call returns may come from, among the
/// callee's arguments, `ReachScan::returns`), a call's result maps those onto what is passed.
fn body_origins(body: &Body, call_returns: &[Option<Origins>]) -> Vec<Origins> {
    let mut origins = vec![Origins::default(); body.locals().len()];
    for i in 0..body.arg_locals().len() {
        if i < 64 {
            origins[i + 1].args |= 1 << i;
        } else {
            origins[i + 1].unknown = true;
        }
    }
    for block in &body.blocks {
        for stmt in &block.statements {
            if let StatementKind::Assign(_, Rvalue::Ref(_, _, place) | Rvalue::AddressOf(_, place)) =
                &stmt.kind
                && !has_deref(place)
            {
                origins[place.local].unknown = true;
            }
        }
    }
    loop {
        let mut changed = false;
        for (bb, block) in body.blocks.iter().enumerate() {
            for stmt in &block.statements {
                // What a write through a pointer stores is not followed: a load gives `unknown`.
                if let StatementKind::Assign(lhs, rvalue) = &stmt.kind
                    && !has_deref(lhs)
                {
                    let value = rvalue_origins(&origins, rvalue);
                    changed |= origins[lhs.local].join(value);
                }
            }
            match &block.terminator.kind {
                TerminatorKind::Call { destination, args, .. } if !has_deref(destination) => {
                    let returned = call_returns.get(bb).copied().flatten();
                    let value = call_result_origins(&origins, returned, args);
                    changed |= origins[destination.local].join(value);
                }
                TerminatorKind::InlineAsm { operands, .. } => {
                    for place in operands.iter().filter_map(|operand| operand.out_place.as_ref()) {
                        if !has_deref(place) {
                            changed |= origins[place.local].join(Origins::UNKNOWN);
                        }
                    }
                }
                _ => {}
            }
        }
        if !changed {
            return origins;
        }
    }
}

/// The origins of the value of `operand`: a place read through a dereference is loaded from
/// memory (`unknown`), a constant that may hold a pointer points to a global (`unknown`).
fn operand_origins(origins: &[Origins], operand: &Operand) -> Origins {
    match operand {
        Operand::Copy(place) | Operand::Move(place) => {
            if has_deref(place) {
                Origins::UNKNOWN
            } else {
                origins[place.local]
            }
        }
        Operand::Constant(constant) => {
            if holds_no_pointers(constant.ty(), 0) {
                Origins::default()
            } else {
                Origins::UNKNOWN
            }
        }
        _ => Origins::UNKNOWN,
    }
}

/// For each block of `body`, where the pointer that its call of an intrinsic returns comes from,
/// among the intrinsic's arguments, if it is pointer arithmetic (`offset`, behind `ptr::add`),
/// derived from its first argument; `None` for other blocks (`body_origins`).
fn intrinsic_call_returns(body: &Body) -> Vec<Option<Origins>> {
    body.blocks
        .iter()
        .map(|block| {
            let TerminatorKind::Call { func, .. } = &block.terminator.kind else { return None };
            let Some(RigidTy::FnDef(def, _)) =
                func.ty(body.locals()).ok().and_then(|ty| ty.kind().rigid().cloned())
            else {
                return None;
            };
            let name = def.as_intrinsic()?.fn_name();
            matches!(name.as_str(), "offset" | "arith_offset" | "ptr_mask")
                .then_some(Origins { args: 1, ..Origins::default() })
        })
        .collect()
}

/// The locals of `body` (the first 128) that it reads by value: a copy or a move of a place with
/// no dereference, a drop of one, and the return place, which its caller reads (`Scan::copy_into`).
fn locals_read_by_value(body: &Body) -> u128 {
    struct Reads(u128);
    impl Reads {
        fn read(&mut self, place: &Place) {
            if !has_deref(place) && place.local < 128 {
                self.0 |= 1 << place.local;
            }
        }
    }
    impl MirVisitor for Reads {
        fn visit_operand(&mut self, operand: &Operand, location: Location) {
            if let Operand::Copy(place) | Operand::Move(place) = operand {
                self.read(place);
            }
            self.super_operand(operand, location);
        }
        fn visit_rvalue(&mut self, rvalue: &Rvalue, location: Location) {
            if let Rvalue::CopyForDeref(place) = rvalue {
                self.read(place);
            }
            self.super_rvalue(rvalue, location);
        }
        fn visit_terminator(&mut self, terminator: &Terminator, location: Location) {
            if let TerminatorKind::Drop { place, .. } = &terminator.kind {
                self.read(place);
            }
            self.super_terminator(terminator, location);
        }
    }
    let mut reads = Reads(1);
    reads.visit_body(body);
    reads.0
}

/// The origins of the result of a call passed `args`, whose callee returns a pointer that may
/// come from its arguments `returned` (`None`: from anywhere, `unknown`). A spread tuple's
/// elements are the callee's arguments from its position on.
fn call_result_origins(
    origins: &[Origins],
    returned: Option<Origins>,
    args: &[Operand],
) -> Origins {
    let Some(returned) = returned else { return Origins::UNKNOWN };
    let mut value = Origins::default();
    for i in 0..64 {
        if returned.args & (1 << i) != 0 {
            match args.get(i).or(args.last()) {
                Some(arg) => {
                    value.join(operand_origins(origins, arg));
                }
                None => return Origins::UNKNOWN,
            }
        }
    }
    value
}

/// The origins of the pointer that a place with a dereference goes through: the value of its
/// local for one dereference, a loaded pointer (`unknown`) for more.
fn place_pointer_origins(origins: &[Origins], place: &Place) -> Origins {
    let derefs = place.projection.iter().filter(|e| matches!(e, ProjectionElem::Deref)).count();
    if derefs == 1 { origins[place.local] } else { Origins::UNKNOWN }
}

/// The origins of the address of `place`: the body's own local without a dereference.
fn place_address_origins(origins: &[Origins], place: &Place) -> Origins {
    if has_deref(place) {
        place_pointer_origins(origins, place)
    } else if place.local < 128 {
        Origins { own: true, locals: 1 << place.local, ..Origins::default() }
    } else {
        Origins { own: true, locals_any: true, ..Origins::default() }
    }
}

/// The origins of the value of `rvalue` (`body_origins`): copies, references, pointer casts and
/// offsets keep the origins of what they come from, aggregates join their operands' (but those
/// of unions, which can make a pointer out of other bytes), a transmute adds `unknown`, and any
/// other value that may be a pointer is `unknown`.
fn rvalue_origins(origins: &[Origins], rvalue: &Rvalue) -> Origins {
    match rvalue {
        Rvalue::Use(operand, ..) | Rvalue::Repeat(operand, _) => operand_origins(origins, operand),
        Rvalue::Ref(_, _, place) | Rvalue::AddressOf(_, place) => {
            place_address_origins(origins, place)
        }
        // A bitwise copy of the value at the place.
        Rvalue::CopyForDeref(place) | Rvalue::Reborrow(_, _, place) => {
            if has_deref(place) {
                Origins::UNKNOWN
            } else {
                origins[place.local]
            }
        }
        Rvalue::Cast(kind, operand, _) => match kind {
            CastKind::PtrToPtr
            | CastKind::FnPtrToPtr
            | CastKind::Subtype
            | CastKind::PointerCoercion(_) => operand_origins(origins, operand),
            CastKind::Transmute => {
                let mut value = operand_origins(origins, operand);
                value.unknown = true;
                value
            }
            CastKind::IntToInt
            | CastKind::FloatToInt
            | CastKind::FloatToFloat
            | CastKind::IntToFloat
            | CastKind::PointerExposeAddress => Origins::default(),
            _ => Origins::UNKNOWN,
        },
        Rvalue::BinaryOp(BinOp::Offset, operand, _) => operand_origins(origins, operand),
        Rvalue::Aggregate(kind, operands) => {
            let mut value = Origins::default();
            for operand in operands {
                value.join(operand_origins(origins, operand));
            }
            if matches!(kind, AggregateKind::Adt(def, ..) if def.kind() == AdtKind::Union) {
                value.unknown = true;
            }
            value
        }
        Rvalue::BinaryOp(..)
        | Rvalue::CheckedBinaryOp(..)
        | Rvalue::UnaryOp(..)
        | Rvalue::Discriminant(_)
        | Rvalue::Len(_) => Origins::default(),
        _ => Origins::UNKNOWN,
    }
}

/// The blocks of `body` from which it can return.
fn returning_blocks(body: &Body) -> Vec<bool> {
    let mut predecessors = vec![Vec::new(); body.blocks.len()];
    let mut returns = vec![false; body.blocks.len()];
    let mut stack = vec![];
    for (bb, block) in body.blocks.iter().enumerate() {
        for succ in block.terminator.successors() {
            predecessors[succ].push(bb);
        }
        if matches!(block.terminator.kind, TerminatorKind::Return) {
            returns[bb] = true;
            stack.push(bb);
        }
    }
    while let Some(bb) = stack.pop() {
        for pred in &predecessors[bb] {
            if !returns[*pred] {
                returns[*pred] = true;
                stack.push(*pred);
            }
        }
    }
    returns
}

/// The global allocation that `constant`, a thin pointer of value `alloc`, points to the start
/// of, if its pointee is the whole allocation: a static, or immutable memory. With it, whether
/// what the allocation holds may lead to mutable memory (a static that holds pointers, memory
/// that points to mutable memory).
fn global_object(constant: &MirConst, alloc: &Allocation) -> Option<(AllocId, bool)> {
    let pointee = match constant.ty().kind().rigid()? {
        RigidTy::Ref(_, pointee, _) | RigidTy::RawPtr(pointee, _) => *pointee,
        _ => return None,
    };
    let [(0, prov)] = alloc.provenance.ptrs.as_slice() else { return None };
    if alloc.read_uint().ok()? != 0 {
        return None;
    }
    match GlobalAlloc::from(prov.0) {
        GlobalAlloc::Static(def) => {
            (def.ty() == pointee).then(|| (prov.0, !holds_no_pointers(pointee, 0)))
        }
        GlobalAlloc::Memory(inner) => {
            let size = pointee.layout().ok()?.shape().size.bytes();
            (inner.mutability == Mutability::Not && size == inner.bytes.len())
                .then(|| (prov.0, !points_to_immutable(&inner)))
        }
        _ => None,
    }
}

/// Whether values of `ty` hold no pointers: scalars other than pointers, and arrays, tuples and
/// ADTs of them (`UnsafeCell` included).
fn holds_no_pointers(ty: Ty, depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    match ty.kind().rigid() {
        Some(
            RigidTy::Bool
            | RigidTy::Char
            | RigidTy::Int(_)
            | RigidTy::Uint(_)
            | RigidTy::Float(_)
            | RigidTy::Never,
        ) => true,
        Some(RigidTy::Array(elem, _)) => holds_no_pointers(*elem, depth + 1),
        Some(RigidTy::Tuple(elems)) => elems.iter().all(|elem| holds_no_pointers(*elem, depth + 1)),
        Some(RigidTy::Adt(def, args)) => def.variants_iter().all(|variant| {
            variant
                .fields()
                .iter()
                .all(|field| holds_no_pointers(field.ty_with_args(args), depth + 1))
        }),
        _ => false,
    }
}

/// Whether every allocation that `alloc` points to, directly or through the allocations it
/// points to, is immutable: functions, vtables, type ids and immutable memory.
fn points_to_immutable(alloc: &Allocation) -> bool {
    let mut work: Vec<AllocId> = alloc.provenance.ptrs.iter().map(|(_, prov)| prov.0).collect();
    let mut seen: HashSet<AllocId> = HashSet::new();
    while let Some(id) = work.pop() {
        if !seen.insert(id) {
            continue;
        }
        if seen.len() > MAX_SCANNED_BODIES {
            return false;
        }
        match GlobalAlloc::from(id) {
            GlobalAlloc::Function(_) | GlobalAlloc::VTable(..) | GlobalAlloc::TypeId { .. } => {}
            GlobalAlloc::Memory(inner) if inner.mutability == Mutability::Not => {
                work.extend(inner.provenance.ptrs.iter().map(|(_, prov)| prov.0));
            }
            _ => return false,
        }
    }
    true
}

/// The blocks of the loop through `head`: the blocks reachable from it that reach it back.
fn strongly_connected(blocks: &[rustc_public::mir::BasicBlock], head: usize) -> HashSet<usize> {
    let mut predecessors = vec![Vec::new(); blocks.len()];
    for (bb, block) in blocks.iter().enumerate() {
        for succ in block.terminator.successors() {
            predecessors[succ].push(bb);
        }
    }
    let reach = |next: &dyn Fn(usize) -> Vec<usize>| {
        let mut seen = HashSet::new();
        let mut stack = next(head);
        while let Some(bb) = stack.pop() {
            if seen.insert(bb) {
                stack.extend(next(bb));
            }
        }
        seen
    };
    let forward = reach(&|bb| blocks[bb].terminator.successors());
    let backward = reach(&|bb| predecessors[bb].clone());
    forward.intersection(&backward).copied().collect()
}

/// The blocks that the entry block reaches without going through `head`: a block outside this
/// set that `head` reaches is dominated by it.
fn reachable_avoiding(blocks: &[rustc_public::mir::BasicBlock], head: usize) -> HashSet<usize> {
    let mut seen = HashSet::new();
    let mut stack = vec![0];
    while let Some(bb) = stack.pop() {
        if bb != head && seen.insert(bb) {
            stack.extend(blocks[bb].terminator.successors());
        }
    }
    seen
}

/// The locals whose own memory the blocks `in_loop` may change directly: written, borrowed
/// mutably, dropped, or whose storage starts or ends there. A write through a pointer changes its
/// pointee, not the local that holds the pointer, unless the pointer points to that local, which
/// `loop_roots` tells from the objects the head forgets.
fn mutated_locals(
    blocks: &[rustc_public::mir::BasicBlock],
    in_loop: &HashSet<usize>,
) -> HashSet<Local> {
    struct Mutated(HashSet<Local>);
    impl MirVisitor for Mutated {
        fn visit_statement(&mut self, stmt: &Statement, location: Location) {
            if let StatementKind::StorageLive(local) | StatementKind::StorageDead(local) = stmt.kind
            {
                self.0.insert(local);
            }
            self.super_statement(stmt, location);
        }
        fn visit_place(&mut self, place: &Place, ptx: PlaceContext, _: Location) {
            if ptx.is_mutating()
                && !place.projection.iter().any(|e| matches!(e, ProjectionElem::Deref))
            {
                self.0.insert(place.local);
            }
        }
    }
    let mut mutated = Mutated(HashSet::new());
    for bb in in_loop {
        mutated.visit_basic_block(&blocks[*bb]);
    }
    mutated.0
}

/// The blocks of the loop at `head` (its natural loop): `head` and the blocks that reach one of
/// its back edges, the edges into `head` from blocks it dominates, without going through `head`.
/// For a loop inside another one, `strongly_connected` also has the outer loop's blocks, which
/// reach the inner head again through the outer loop's back edge; they are not in the inner loop,
/// and their edges into the inner head enter it.
fn natural_loop(blocks: &[rustc_public::mir::BasicBlock], head: usize) -> HashSet<usize> {
    let mut predecessors = vec![Vec::new(); blocks.len()];
    for (bb, block) in blocks.iter().enumerate() {
        for succ in block.terminator.successors() {
            predecessors[succ].push(bb);
        }
    }
    let cycle = strongly_connected(blocks, head);
    let outside = reachable_avoiding(blocks, head);
    let mut stack: Vec<usize> = predecessors[head]
        .iter()
        .copied()
        .filter(|pred| cycle.contains(pred) && !outside.contains(pred))
        .collect();
    let mut seen: HashSet<usize> = HashSet::from([head]);
    while let Some(bb) = stack.pop() {
        if seen.insert(bb) {
            stack.extend(predecessors[bb].iter().copied());
        }
    }
    seen.retain(|bb| cycle.contains(bb));
    seen
}

/// The heads of the loops with a contract of `body`, by the instance of the register function
/// their latch calls: the target of the latch's call.
fn loop_heads_by_register(tcx: TyCtxt, body: &MutableBody) -> HashMap<Instance, Vec<usize>> {
    let mut result: HashMap<Instance, Vec<usize>> = HashMap::new();
    for block in body.blocks().iter() {
        let TerminatorKind::Call { func, target: Some(head), .. } = &block.terminator.kind else {
            continue;
        };
        let Some((def, args)) = fn_def(body, func) else { continue };
        if KaniAttributes::for_def_id(tcx, def.def_id()).fn_marker()
            != Some(Symbol::intern("kani_register_loop_contract"))
        {
            continue;
        }
        let Ok(register_fn) = Instance::resolve(def, &args) else { continue };
        result.entry(register_fn).or_default().push(*head);
    }
    result
}

/// At most this many relations between the pointers of a loop that carries pointers
/// (`LoopCarried::rels`); a loop with more gives every pointer it assigns the unknown tag.
const MAX_LOOP_RELATIONS: usize = 96;

/// Whether `place` is inside a `Box` (its local, or a field on the way, is one).
fn place_in_box(body: &MutableBody, place: &Place) -> bool {
    let is_box = |ty: Ty| matches!(ty.kind().rigid(), Some(RigidTy::Adt(def, _)) if def.is_box());
    is_box(body.locals()[place.local].ty)
        || place
            .projection
            .iter()
            .any(|elem| matches!(elem, ProjectionElem::Field(_, ty) if is_box(*ty)))
}

/// The locals each statement of a block mentions, and its terminator, in order, as many times as
/// it mentions each (outside debug information).
#[derive(Default)]
struct BlockMentions {
    stmts: Vec<Vec<Local>>,
    term: Vec<Local>,
    cur: Vec<Local>,
}

impl MirVisitor for BlockMentions {
    fn visit_statement(&mut self, stmt: &Statement, location: Location) {
        self.cur.clear();
        self.super_statement(stmt, location);
        self.stmts.push(std::mem::take(&mut self.cur));
    }
    fn visit_terminator(&mut self, term: &rustc_public::mir::Terminator, location: Location) {
        self.cur.clear();
        self.super_terminator(term, location);
        self.term = std::mem::take(&mut self.cur);
    }
    fn visit_var_debug_info(&mut self, _: &rustc_public::mir::VarDebugInfo) {}
    fn visit_local(&mut self, local: &Local, _: PlaceContext, _: Location) {
        self.cur.push(*local);
    }
}

/// The locals one instruction uses and the one it assigns whole, from the locals it mentions:
/// an assignment of a whole local, a call's whole destination and a storage marker define their
/// local (the marker uses none); every other mention is a use.
fn uses_and_def(mut mentions: Vec<Local>, def: Option<Local>) -> (Vec<Local>, Option<Local>) {
    if let Some(def) = def
        && let Some(at) = mentions.iter().position(|local| *local == def)
    {
        mentions.remove(at);
    }
    (mentions, def)
}

/// The blocks reachable from the entry, in the reverse postorder in which codegen emits them
/// (`codegen::block::reverse_postorder`: a depth-first walk from block 0 over each terminator's
/// successors in order).
fn reverse_postorder_blocks(blocks: &[rustc_public::mir::BasicBlock]) -> Vec<usize> {
    let mut visited: HashSet<usize> = HashSet::new();
    let mut postorder: Vec<usize> = vec![];
    // An explicit stack of (block, index of the next successor to visit).
    let mut stack: Vec<(usize, usize)> = vec![];
    if !blocks.is_empty() {
        visited.insert(0);
        stack.push((0, 0));
    }
    while let Some((bb, next)) = stack.pop() {
        let succs = blocks[bb].terminator.successors();
        if next < succs.len() {
            stack.push((bb, next + 1));
            let succ = succs[next];
            if visited.insert(succ) {
                stack.push((succ, 0));
            }
        } else {
            postorder.push(bb);
        }
    }
    postorder.reverse();
    postorder
}

/// The locals live where block `target` starts (`live_in_blocks`).
fn live_at_block_entry(blocks: &[rustc_public::mir::BasicBlock], target: usize) -> HashSet<Local> {
    live_in_blocks(blocks).swap_remove(target)
}

/// The locals live where each block starts: those that a path from there may use before it
/// assigns them whole or ends their storage (a backward fixpoint over the blocks).
fn live_in_blocks(blocks: &[rustc_public::mir::BasicBlock]) -> Vec<HashSet<Local>> {
    // For each block, the locals it uses before assigning them (`r#gen`) and those it assigns
    // (`kill`): the locals live at its start are `r#gen` and those live at its end but not in
    // `kill`.
    let summaries: Vec<(HashSet<Local>, HashSet<Local>)> = blocks
        .iter()
        .map(|block| {
            let mut mentions = BlockMentions::default();
            mentions.visit_basic_block(block);
            let mut r#gen: HashSet<Local> = HashSet::new();
            let mut kill: HashSet<Local> = HashSet::new();
            let mut step = |(uses, def): (Vec<Local>, Option<Local>)| {
                if let Some(def) = def {
                    r#gen.remove(&def);
                    kill.insert(def);
                }
                r#gen.extend(uses);
            };
            let term_def = match &block.terminator.kind {
                TerminatorKind::Call { destination, .. } if destination.projection.is_empty() => {
                    Some(destination.local)
                }
                _ => None,
            };
            step(uses_and_def(std::mem::take(&mut mentions.term), term_def));
            for (stmt, stmt_mentions) in block.statements.iter().zip(mentions.stmts).rev() {
                let (stmt_mentions, def) = match &stmt.kind {
                    StatementKind::Assign(lhs, _) if lhs.projection.is_empty() => {
                        (stmt_mentions, Some(lhs.local))
                    }
                    StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                        (vec![], Some(*local))
                    }
                    _ => (stmt_mentions, None),
                };
                step(uses_and_def(stmt_mentions, def));
            }
            (r#gen, kill)
        })
        .collect();
    let mut live_in: Vec<HashSet<Local>> = vec![HashSet::new(); blocks.len()];
    loop {
        let mut changed = false;
        for bb in (0..blocks.len()).rev() {
            let mut live: HashSet<Local> = HashSet::new();
            for succ in blocks[bb].terminator.successors() {
                live.extend(live_in[succ].iter().copied());
            }
            let (r#gen, kill) = &summaries[bb];
            live.retain(|local| !kill.contains(local));
            live.extend(r#gen.iter().copied());
            if live != live_in[bb] {
                live_in[bb] = live;
                changed = true;
            }
        }
        if !changed {
            break live_in;
        }
    }
}

/// The locals whose values the body may derive from `root`'s, `root` included: a flow-insensitive
/// fixpoint over every assignment whose source mentions one of them, and every call that is passed
/// one, in the blocks that can run: not in those behind a constant condition
/// (`constant_dead_blocks`), such as the closures that the loop contract macros only type-check
/// (`if false { .. }`), which borrow the variables of a clause.
fn derived_locals(blocks: &[rustc_public::mir::BasicBlock], root: Local) -> HashSet<Local> {
    let dead = constant_dead_blocks(blocks);
    let mentions: Vec<BlockMentions> = blocks
        .iter()
        .map(|block| {
            let mut mentions = BlockMentions::default();
            mentions.visit_basic_block(block);
            mentions
        })
        .collect();
    let mut derived: HashSet<Local> = HashSet::from([root]);
    loop {
        let mut changed = false;
        for (bb, (block, block_mentions)) in blocks.iter().zip(&mentions).enumerate() {
            if dead.contains(&bb) {
                continue;
            }
            for (stmt, stmt_mentions) in block.statements.iter().zip(&block_mentions.stmts) {
                if let StatementKind::Assign(lhs, _) = &stmt.kind {
                    let (uses, _) = uses_and_def(stmt_mentions.clone(), Some(lhs.local));
                    if uses.iter().any(|local| derived.contains(local)) {
                        changed |= derived.insert(lhs.local);
                    }
                }
            }
            if let TerminatorKind::Call { destination, .. } = &block.terminator.kind {
                let (uses, _) = uses_and_def(block_mentions.term.clone(), Some(destination.local));
                if uses.iter().any(|local| derived.contains(local)) {
                    changed |= derived.insert(destination.local);
                }
            }
        }
        if !changed {
            break derived;
        }
    }
}

/// For each loop with a contract in `body`, by the instance of the function its latch calls to
/// register the contract: the locals at or after `first_ghost` (the ones the checks added) that
/// the loop writes. They are ghost state (the tags of pointers and the checks' temporaries), which
/// the user cannot name in a loop modifies clause, so codegen adds them to an explicit one; the
/// tags among them are reset where the loop starts (see `Instrumenter::run`).
fn loop_ghost_locals(
    tcx: TyCtxt,
    body: &MutableBody,
    first_ghost: usize,
) -> Vec<(Instance, Vec<Local>)> {
    let blocks = body.blocks();
    let mut result = vec![];
    for block in blocks.iter() {
        let TerminatorKind::Call { func, target: Some(head), .. } = &block.terminator.kind else {
            continue;
        };
        let Some((def, args)) = fn_def(body, func) else { continue };
        if KaniAttributes::for_def_id(tcx, def.def_id()).fn_marker()
            != Some(Symbol::intern("kani_register_loop_contract"))
        {
            continue;
        }
        let Ok(register_fn) = Instance::resolve(def, &args) else { continue };
        // The loop: the natural loop of the head that the block registering the contract (the
        // loop's latch) jumps to. With the blocks that reach the head back through an outer
        // loop, an inner loop's write set would have the outer loop's ghost locals, and CBMC
        // would havoc them at the inner head: the outer loop's roots (`common`), which its latch
        // reads, among them.
        let in_loop = natural_loop(blocks, *head);
        let mut written: Vec<Local> = in_loop
            .iter()
            .flat_map(|bb| {
                let block = &blocks[*bb];
                block
                    .statements
                    .iter()
                    .filter_map(|stmt| match &stmt.kind {
                        StatementKind::Assign(place, _) => Some(place.local),
                        _ => None,
                    })
                    .chain(match &block.terminator.kind {
                        TerminatorKind::Call { destination, .. } => Some(destination.local),
                        _ => None,
                    })
            })
            .filter(|local| *local >= first_ghost)
            // CBMC does not support zero-sized targets, which cannot be modified anyway.
            .filter(|local| {
                !body.locals()[*local]
                    .ty
                    .layout()
                    .is_ok_and(|layout| layout.shape().size.bytes() == 0)
            })
            .collect();
        written.sort();
        written.dedup();
        if !written.is_empty() {
            result.push((register_fn, written));
        }
    }
    result
}

/// Whether `instance` is a candidate for the panic shortcut: a function of the standard library
/// declared to return `!`, other than the ones that end the process (`exit`, `abort`). The shortcut
/// applies to it only if `PanicOnlyCheck` also shows that every execution that enters it fails a
/// property.
///
/// The return type is the declared one, before the generic arguments are substituted: a generic
/// function whose return type is a type parameter instantiated with `!`
/// (`Option::map_or_else::<!, _, _>`, `thread::scope::<_, !>`) runs the closures and trait methods
/// it is given, so it is ordinary code, and so are the shims (`FnOnce::call_once` of a function
/// that returns `!`). The names are those of the definition: the generic arguments name the
/// caller's types, whose names say nothing about the function.
fn is_panic_only(instance: Instance) -> bool {
    if !matches!(instance.kind, InstanceKind::Item) {
        return false;
    }
    let TyKind::RigidTy(RigidTy::FnDef(def, _)) = instance.ty().kind() else {
        return false;
    };
    if !matches!(def.fn_sig().skip_binder().output().kind(), TyKind::RigidTy(RigidTy::Never)) {
        return false;
    }
    let krate = def.krate().name;
    let name = def.name();
    matches!(krate.as_str(), "core" | "std" | "alloc")
        && !name.contains("exit")
        && !name.contains("abort")
}

/// Whether the panic shortcut may apply in `unit` (`AliasingPass::skip_panic_only`). The shortcut
/// relies on every panic, abort and failed `Assert` being a failed property, and `PanicOnlyCheck`
/// relies on the MIR the compiler built being the MIR Kani compiles. So the shortcut is off when:
/// - a panic may end an execution without a failure (the argument, from `panic_not_failure`): a
///   harness expects a panic, checks a contract that permits one, or `--prove-safety-only` is on;
/// - the unit replaces function bodies (stubs, `stub_verified`).
///
/// Without the checks it returns at once: the pass is not run, and nothing else reads the value.
pub fn panic_shortcut_enabled(
    queries: &QueryDb,
    unit: &CodegenUnit,
    panic_not_failure: Option<PanicNotFailure>,
) -> bool {
    queries.args().ub_check.contains(&ExtraChecks::Aliasing)
        && panic_not_failure.is_none()
        && unit.stubs.is_empty()
        && unit.harnesses.iter().all(|harness| {
            harness
                .def
                .tool_attrs(&["kanitool".to_string(), "stub_verified".to_string()])
                .is_empty()
        })
}

/// Whether `harness` checks the contract of a function whose check can permit a panic: its check
/// closure (the one `FunctionWithContractPass` runs for the target of `proof_for_contract`, or of
/// an automatic harness) calls `set_panics_only_if` or `set_panics_if`. When the closure cannot be
/// found or read, the answer is yes, so the shortcut is off.
fn checks_contract_permitting_panics(tcx: TyCtxt, queries: &QueryDb, harness: Instance) -> bool {
    let generic_args = harness.args().0;
    let target = if matches!(queries.args().reachability_analysis, ReachabilityType::AllFns)
        && !generic_args.is_empty()
    {
        // An automatic harness: its first generic argument is the function it verifies.
        match generic_args[0].ty().and_then(|ty| ty.kind().fn_def().map(|(def, _)| def)) {
            Some(def) => def,
            None => return true,
        }
    } else {
        match KaniAttributes::for_instance(tcx, harness).interpret_for_contract_attribute() {
            Some(def) => def,
            None => return false,
        }
    };
    let Some(contract) = KaniAttributes::for_def_id(tcx, target.def_id()).contract_attributes()
    else {
        // No contract, so no check closure: the target runs as written.
        return false;
    };
    let Some(body) = fn_def_body_without_tail_calls(tcx, target) else { return true };
    // The check closure is the one the contract macros bind to its name: the binding comes from
    // their expansion (a binding of the same name that user code wrote is not it).
    let check = body.var_debug_info.iter().find_map(|info| {
        if info.name.as_str() != contract.checked_with.as_str()
            || !from_kani_macros(tcx, info.source_info.span)
        {
            return None;
        }
        let ty = match &info.value {
            VarDebugInfoContents::Place(place) => place.ty(body.locals()).ok()?,
            VarDebugInfoContents::Const(op) => op.ty(),
        };
        match ty.kind() {
            TyKind::RigidTy(RigidTy::Closure(def, _)) => Some(def),
            _ => None,
        }
    });
    let Some(check_body) = check.and_then(|def| def.body()) else { return true };
    check_body.blocks.iter().any(|block| {
        let TerminatorKind::Call { func, .. } = &block.terminator.kind else { return false };
        let Some(RigidTy::FnDef(def, _)) =
            func.ty(check_body.locals()).ok().and_then(|ty| ty.kind().rigid().cloned())
        else {
            return false;
        };
        matches!(
            KaniFunction::try_from(def),
            Ok(KaniFunction::Model(KaniModel::SetPanicsOnlyIf | KaniModel::SetPanicsIf))
        )
    })
}

/// Bounds on the call tree `PanicOnlyCheck` reads for one function: past them it gives up, and the
/// function is instrumented.
const PANIC_ONLY_MAX_DEPTH: usize = 8;
const PANIC_ONLY_MAX_BODIES: usize = 64;

/// The check behind the panic shortcut. `fails(f, true, _)`: every execution that enters `f` ends
/// at a failed property. `fails(f, false, _)`: every execution that enters `f` returns from it or
/// ends at a failed property.
///
/// The shortcut runs a function, and everything it calls, without the checks. That is sound only
/// if no execution that enters it can end without a failed property: otherwise Kani could report
/// success for accesses the checks never saw. A path ends without a failed property only at a
/// return or at an assumption that cuts it (`kani::assume`, the inductive step of a loop contract,
/// a contract's postcondition, CBMC's model of C `abort`). So the check accepts a body only if
/// every terminator reachable from its entry is a jump, a branch, an assertion (`Assert`,
/// `Unreachable`, which Kani compiles to an assertion before any assumption), a call of a panic
/// (`is_panic_sink`: Kani replaces it with a failed assertion), of the intrinsics `abort`,
/// `abort_immediate` or `unreachable` (failed assertions too), of one of a few intrinsics that
/// only compute a value, or of a function the check accepts in turn; and a return only where the
/// function may return. Anything else rejects the body: calls through pointers or `dyn` (code it
/// cannot see), foreign functions, Kani's functions (assumptions, loop contracts, nondeterminism),
/// other intrinsics, drops (destructors), inline assembly. Statements cannot end a path: Kani
/// compiles the checks they carry to an assertion before any assumption. A loop fails at its
/// unwinding assertion or keeps the verification from ending (Kani runs CBMC with
/// `--no-self-loops-to-assumptions`); it never ends a path without a failure.
///
/// It reads the MIR the compiler built (`Instance::body`), so the pass disables the shortcut for
/// units that replace bodies (stubs, verified contracts).
struct PanicOnlyCheck<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    cache: &'a mut HashMap<(Instance, bool), bool>,
    /// The functions being checked: a recursive call rejects the function.
    active: HashSet<Instance>,
    /// How many more bodies this check may read.
    budget: usize,
}

impl<'a, 'tcx> PanicOnlyCheck<'a, 'tcx> {
    fn new(tcx: TyCtxt<'tcx>, cache: &'a mut HashMap<(Instance, bool), bool>) -> Self {
        PanicOnlyCheck { tcx, cache, active: HashSet::new(), budget: PANIC_ONLY_MAX_BODIES }
    }

    /// See the type. `diverges`: `instance` must not return.
    fn fails(&mut self, instance: Instance, diverges: bool, depth: usize) -> bool {
        if let Some(known) = self.cache.get(&(instance, diverges)) {
            return *known;
        }
        if depth > PANIC_ONLY_MAX_DEPTH || self.budget == 0 || !self.active.insert(instance) {
            return false;
        }
        self.budget -= 1;
        let body = body_without_tail_calls(self.tcx, instance);
        if body.is_none() {
            trace!(function = ?instance.name(), "panic shortcut check: no body");
        }
        let accepted = body.is_some_and(|body| self.body_fails(&body, diverges, depth));
        self.active.remove(&instance);
        debug!(function = ?instance.name(), diverges, accepted, "panic shortcut check");
        self.cache.insert((instance, diverges), accepted);
        accepted
    }

    fn body_fails(&mut self, body: &Body, diverges: bool, depth: usize) -> bool {
        let mut seen = HashSet::from([0usize]);
        let mut todo = vec![0usize];
        while let Some(bb) = todo.pop() {
            let successors = match &body.blocks[bb].terminator.kind {
                TerminatorKind::Goto { target } => vec![*target],
                TerminatorKind::SwitchInt { targets, .. } => targets.all_targets(),
                TerminatorKind::Assert { target, .. } => vec![*target],
                TerminatorKind::Unreachable => vec![],
                TerminatorKind::Return if !diverges => vec![],
                TerminatorKind::Call { func, target, .. } => {
                    if !self.call_fails(body, func, target.is_some(), depth) {
                        trace!(bb, ?func, "panic shortcut check: call rejected");
                        return false;
                    }
                    target.iter().copied().collect()
                }
                kind => {
                    trace!(bb, ?kind, "panic shortcut check: terminator rejected");
                    return false;
                }
            };
            for succ in successors {
                if seen.insert(succ) {
                    todo.push(succ);
                }
            }
        }
        true
    }

    /// Whether every execution of the call `func` (which may return iff `returns`) returns from it
    /// or ends at a failed property.
    fn call_fails(&mut self, body: &Body, func: &Operand, returns: bool, depth: usize) -> bool {
        let Some(RigidTy::FnDef(def, args)) =
            func.ty(body.locals()).ok().and_then(|ty| ty.kind().rigid().cloned())
        else {
            // A call through a function pointer.
            return false;
        };
        if is_panic_sink(self.tcx, def) {
            return true;
        }
        let Ok(callee) = Instance::resolve(def, &args) else { return false };
        match callee.kind {
            InstanceKind::Intrinsic => {
                let name = callee.intrinsic_name().map(|name| name.to_string()).unwrap_or_default();
                match name.as_str() {
                    "abort" | "abort_immediate" | "unreachable" => true,
                    "caller_location"
                    | "ub_checks"
                    | "cold_path"
                    | "likely"
                    | "unlikely"
                    | "assert_inhabited"
                    | "assert_zero_valid"
                    | "assert_mem_uninitialized_valid" => returns,
                    _ => false,
                }
            }
            InstanceKind::Item | InstanceKind::Shim => {
                !callee.is_foreign_item()
                    && KaniFunction::try_from(callee).is_err()
                    && is_instrumented(callee)
                    && self.fails(callee, !returns, depth + 1)
            }
            InstanceKind::LlvmIntrinsic | InstanceKind::Virtual { .. } => false,
        }
    }
}

/// Bounds on the call tree `ReadOnlyCheck` reads for one function: past them, the function counts
/// as one that may write.
const READ_ONLY_MAX_DEPTH: usize = 12;
const READ_ONLY_MAX_BODIES: usize = 128;

/// The intrinsics that compute a value, or only read memory, which a read-only function may call
/// (`ReadOnlyCheck`). None writes or frees memory, exposes a pointer or runs other code.
const READ_ONLY_INTRINSICS: &[&str] = &[
    "add_with_overflow",
    "align_of_val",
    "arith_offset",
    "assert_inhabited",
    "assert_mem_uninitialized_valid",
    "assert_zero_valid",
    "assume",
    "bitreverse",
    "bswap",
    "caller_location",
    "cold_path",
    "ctlz",
    "ctlz_nonzero",
    "ctpop",
    "cttz",
    "cttz_nonzero",
    "discriminant_value",
    "disjoint_bitor",
    "exact_div",
    "likely",
    "min_align_of_val",
    "mul_with_overflow",
    "offset",
    "ptr_guaranteed_cmp",
    "ptr_metadata",
    "read_via_copy",
    "rotate_left",
    "rotate_right",
    "saturating_add",
    "saturating_sub",
    "size_of_val",
    "sub_with_overflow",
    "three_way_compare",
    "transmute",
    "transmute_unchecked",
    "ub_checks",
    "unchecked_add",
    "unchecked_div",
    "unchecked_mul",
    "unchecked_rem",
    "unchecked_shl",
    "unchecked_shr",
    "unchecked_sub",
    "unlikely",
    "wrapping_add",
    "wrapping_mul",
    "wrapping_sub",
];

/// The check behind `Instrumenter::read_only_entry`: whether no execution of a function, nor of
/// anything it calls, writes or frees memory, exposes a pointer, or runs code the check cannot
/// see. Reads of memory and the creation of references (which read) are allowed.
///
/// It accepts a body if, in every block reachable from its entry (the unwinding blocks, which
/// Kani does not run, aside; a branch on a local that holds one known value wherever it is read,
/// `constant_locals`, follows only that value's target):
/// - every assignment writes a local whose address the body never takes, not through a pointer
///   (no pointer can reach such a local), and its value is not a cast that exposes a pointer or
///   makes one from an exposed address;
/// - every other statement is a storage marker of such a local, an assumption or a no-op: not a
///   write of a discriminant or `copy_nonoverlapping`;
/// - every terminator is a jump, a branch, an assertion, a return, `Unreachable`, or a direct call
///   that passes nothing in place (its `move` arguments are distinct such locals, and its
///   destination is such a local too) of a panic (`is_panic_sink`, a failed assertion), of one of
///   `READ_ONLY_INTRINSICS`, of the function that gives a contract's mode (`ORIGINAL` when
///   `contracts_original`), or of a function with a body that the checks instrument and that the
///   check accepts in turn (not a `Formatter` helper that `RustcIntrinsicsPass` sends to a Kani
///   model, `fmt_derive_helper_model`).
///
/// Anything else rejects the body: drops (destructors), calls through pointers or `dyn`, foreign
/// functions, shims, Kani's functions, other intrinsics (atomics, copies, volatile accesses),
/// inline assembly, recursion. Writes through `Cell` or `UnsafeCell` are writes through pointers
/// or calls of rejected intrinsics, so they reject it too.
///
/// It reads the MIR the compiler built (`Instance::body`) for the callees, so the pass does not use
/// it in units that replace bodies (stubs, verified contracts).
struct ReadOnlyCheck<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    cache: &'a mut HashMap<Instance, bool>,
    /// Whether every contract runs its original body (`contracts_run_original`).
    contracts_original: bool,
    /// The functions being checked: a recursive call rejects the function.
    active: HashSet<Instance>,
    /// How many more bodies this check may read.
    budget: usize,
}

impl<'a, 'tcx> ReadOnlyCheck<'a, 'tcx> {
    fn new(
        tcx: TyCtxt<'tcx>,
        cache: &'a mut HashMap<Instance, bool>,
        contracts_original: bool,
    ) -> Self {
        ReadOnlyCheck {
            tcx,
            cache,
            contracts_original,
            active: HashSet::new(),
            budget: READ_ONLY_MAX_BODIES,
        }
    }

    /// Whether no execution of `instance`, the body rustc built, writes or frees memory.
    fn instance_reads_only(&mut self, instance: Instance, depth: usize) -> bool {
        if let Some(known) = self.cache.get(&instance) {
            return *known;
        }
        if depth > READ_ONLY_MAX_DEPTH || self.budget == 0 || !self.active.insert(instance) {
            return false;
        }
        self.budget -= 1;
        let accepted = body_without_tail_calls(self.tcx, instance)
            .is_some_and(|body| self.body_reads_only(&body, depth));
        self.active.remove(&instance);
        debug!(function = ?instance.name(), accepted, "read-only check");
        self.cache.insert(instance, accepted);
        accepted
    }

    /// Whether no execution of `body` writes or frees memory. See the type.
    fn body_reads_only(&mut self, body: &Body, depth: usize) -> bool {
        let memory: HashSet<Local> = body
            .blocks
            .iter()
            .flat_map(|block| &block.statements)
            .filter_map(|stmt| match &stmt.kind {
                StatementKind::Assign(
                    _,
                    Rvalue::Ref(_, _, place) | Rvalue::AddressOf(_, place),
                ) if !has_deref(place) => Some(place.local),
                _ => None,
            })
            .collect();
        let outside = |place: &Place| !has_deref(place) && !memory.contains(&place.local);
        let values = self.constant_locals(body, &memory);
        let mut seen = HashSet::from([0usize]);
        let mut todo = vec![0usize];
        while let Some(bb) = todo.pop() {
            let block = &body.blocks[bb];
            for stmt in &block.statements {
                let accepted = match &stmt.kind {
                    StatementKind::Assign(lhs, rvalue) => {
                        outside(lhs)
                            && !matches!(
                                rvalue,
                                Rvalue::Cast(
                                    CastKind::PointerExposeAddress
                                        | CastKind::PointerWithExposedProvenance,
                                    ..
                                )
                            )
                    }
                    StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                        !memory.contains(local)
                    }
                    StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(_))
                    | StatementKind::FakeRead(..)
                    | StatementKind::PlaceMention(_)
                    | StatementKind::AscribeUserType { .. }
                    | StatementKind::Coverage(_)
                    | StatementKind::ConstEvalCounter
                    | StatementKind::Nop => true,
                    _ => false,
                };
                if !accepted {
                    trace!(bb, kind = ?stmt.kind, "read-only check: statement rejected");
                    return false;
                }
            }
            let successors = match &block.terminator.kind {
                TerminatorKind::Goto { target } => vec![*target],
                TerminatorKind::SwitchInt { discr, targets } => {
                    let known = match discr {
                        Operand::Copy(place) | Operand::Move(place)
                            if place.projection.is_empty() =>
                        {
                            values.get(&place.local).copied()
                        }
                        Operand::Constant(constant) => const_bits(constant),
                        _ => None,
                    };
                    match known {
                        Some(value) => vec![
                            targets
                                .branches()
                                .find(|(branch, _)| *branch == value)
                                .map_or(targets.otherwise(), |(_, target)| target),
                        ],
                        None => targets.all_targets(),
                    }
                }
                TerminatorKind::Assert { target, .. } => vec![*target],
                TerminatorKind::Return | TerminatorKind::Unreachable => vec![],
                TerminatorKind::Call { func, args, destination, target, .. } => {
                    if !self.call_reads_only(body, func, args, destination, &memory, depth) {
                        trace!(bb, ?func, "read-only check: call rejected");
                        return false;
                    }
                    target.iter().copied().collect()
                }
                kind => {
                    trace!(bb, ?kind, "read-only check: terminator rejected");
                    return false;
                }
            };
            for succ in successors {
                if seen.insert(succ) {
                    todo.push(succ);
                }
            }
        }
        true
    }

    /// The locals of `body` that hold one known value wherever the body reads them: a constant, or
    /// the result of the function that gives a contract's mode when every contract runs its
    /// original body (`ORIGINAL`, 0, the value `FunctionWithContractPass` sets). A local counts
    /// only if it is neither an argument, whose value on entry is the caller's, nor the return
    /// place, if its address is never taken (`memory`), and if every write to it assigns that same
    /// value to the whole local. Any other write rules it out: an assignment of another value or to
    /// a projection of it, a call's destination (but the mode's), an output of inline assembly or a
    /// `SetDiscriminant`. A local that does not count makes the check follow every branch on it.
    fn constant_locals(&self, body: &Body, memory: &HashSet<Local>) -> HashMap<Local, u128> {
        // The value every write gives each local written so far, `None` if some write gives
        // another or an unknown one.
        let mut values: HashMap<Local, Option<u128>> = HashMap::new();
        let mut write = |local: Local, value: Option<u128>| {
            let known = values.entry(local).or_insert(value);
            if *known != value {
                *known = None;
            }
        };
        for block in &body.blocks {
            for stmt in &block.statements {
                match &stmt.kind {
                    StatementKind::Assign(lhs, rvalue) => {
                        let value = match rvalue {
                            Rvalue::Use(Operand::Constant(constant), _)
                                if lhs.projection.is_empty() =>
                            {
                                const_bits(constant)
                            }
                            _ => None,
                        };
                        write(lhs.local, value);
                    }
                    StatementKind::SetDiscriminant { place, .. } => write(place.local, None),
                    _ => {}
                }
            }
            match &block.terminator.kind {
                TerminatorKind::Call { func, destination, .. } => {
                    let mode = self.contracts_original
                        && destination.projection.is_empty()
                        && func
                            .ty(body.locals())
                            .ok()
                            .and_then(|ty| ty.kind().rigid().cloned())
                            .is_some_and(|ty| {
                                matches!(ty, RigidTy::FnDef(def, _) if is_contract_mode_fn(self.tcx, def))
                            });
                    write(destination.local, mode.then_some(0));
                }
                TerminatorKind::InlineAsm { operands, .. } => {
                    for operand in operands {
                        if let Some(place) = &operand.out_place {
                            write(place.local, None);
                        }
                    }
                }
                _ => {}
            }
        }
        let args = body.arg_locals().len();
        values
            .into_iter()
            .filter(|(local, _)| *local > args && !memory.contains(local))
            .filter_map(|(local, value)| Some((local, value?)))
            .collect()
    }

    /// Whether the call of `func` writes or frees no memory, and passes nothing in place.
    fn call_reads_only(
        &mut self,
        body: &Body,
        func: &Operand,
        args: &[Operand],
        destination: &Place,
        memory: &HashSet<Local>,
        depth: usize,
    ) -> bool {
        let plain = |place: &Place| place.projection.is_empty() && !memory.contains(&place.local);
        if has_deref(destination) || memory.contains(&destination.local) {
            return false;
        }
        let mut moved = HashSet::new();
        for arg in args {
            if let Operand::Move(place) = arg
                && (!plain(place) || place.local == destination.local || !moved.insert(place.local))
            {
                return false;
            }
        }
        let Some(RigidTy::FnDef(def, fn_args)) =
            func.ty(body.locals()).ok().and_then(|ty| ty.kind().rigid().cloned())
        else {
            // A call through a function pointer.
            return false;
        };
        if is_panic_sink(self.tcx, def) {
            return true;
        }
        if is_contract_mode_fn(self.tcx, def) {
            return self.contracts_original;
        }
        // `RustcIntrinsicsPass` later sends the call to a Kani model, not to the body read here.
        if fmt_derive_helper_model(&self.tcx, def.def_id()).is_some() {
            return false;
        }
        let Ok(callee) = Instance::resolve(def, &fn_args) else { return false };
        match callee.kind {
            InstanceKind::Intrinsic => callee
                .intrinsic_name()
                .is_some_and(|name| READ_ONLY_INTRINSICS.contains(&name.as_str())),
            InstanceKind::Item => {
                !callee.is_foreign_item()
                    && callee.has_body()
                    && KaniFunction::try_from(callee).is_err()
                    && is_instrumented(callee)
                    && self.instance_reads_only(callee, depth + 1)
            }
            InstanceKind::Shim | InstanceKind::LlvmIntrinsic | InstanceKind::Virtual { .. } => {
                false
            }
        }
    }
}

/// Whether `def` is the function by which a contract's code picks its mode
/// (`kani_contract_mode`, which `FunctionWithContractPass` replaces with the mode).
fn is_contract_mode_fn(tcx: TyCtxt, def: FnDef) -> bool {
    KaniAttributes::for_def_id(tcx, def.def_id())
        .fn_marker()
        .is_some_and(|marker| marker.as_str() == "kani_contract_mode")
}

/// The bits of an integer or boolean constant, if it is one.
fn const_bits(constant: &ConstOperand) -> Option<u128> {
    match constant.const_.kind() {
        ConstantKind::Allocated(alloc) => alloc.read_uint().ok(),
        _ => None,
    }
}

/// How deep `may_hold_pointer` looks into a type before it answers yes.
const MAX_POINTER_SEARCH_DEPTH: usize = 64;

/// Whether a value of type `ty` may hold a pointer at any depth: a reference, a raw pointer, a
/// `Box`, a trait object or a value whose parts the walk cannot see (a coroutine, a foreign or
/// generic type), in the fields of any variant, the elements of arrays, slices and tuples, or
/// the captures of closures. Function pointers hold no data pointer.
fn may_hold_pointer(tcx: TyCtxt, ty: Ty) -> bool {
    fn walk<'tcx>(
        tcx: TyCtxt<'tcx>,
        ty: rustc_middle::ty::Ty<'tcx>,
        seen: &mut HashSet<rustc_middle::ty::Ty<'tcx>>,
        depth: usize,
    ) -> bool {
        use rustc_middle::ty::TyKind as K;
        if depth > MAX_POINTER_SEARCH_DEPTH {
            return true;
        }
        // A type met again inside itself: its first visit walks the rest of it.
        if !seen.insert(ty) {
            return false;
        }
        let typing_env = TypingEnv::fully_monomorphized();
        let normalize = |ty: Unnormalized<'tcx, rustc_middle::ty::Ty<'tcx>>| {
            tcx.normalize_erasing_regions(typing_env, ty)
        };
        match ty.kind() {
            K::Bool | K::Char | K::Int(_) | K::Uint(_) | K::Float(_) | K::Str | K::Never => false,
            K::FnDef(..) | K::FnPtr(..) => false,
            K::Array(elem, _) | K::Slice(elem) | K::Pat(elem, _) => {
                walk(tcx, normalize(Unnormalized::new(elem)), seen, depth + 1)
            }
            K::Tuple(elems) => elems
                .iter()
                .any(|elem| walk(tcx, normalize(Unnormalized::new(elem)), seen, depth + 1)),
            K::Adt(def, args) => {
                def.is_box()
                    || def
                        .all_fields()
                        .any(|field| walk(tcx, normalize(field.ty(tcx, args)), seen, depth + 1))
            }
            K::Closure(_, args) => args
                .as_closure()
                .upvar_tys()
                .iter()
                .any(|upvar| walk(tcx, normalize(Unnormalized::new(upvar)), seen, depth + 1)),
            _ => true,
        }
    }
    walk(tcx, rustc_internal::internal(tcx, ty), &mut HashSet::new(), 0)
}

/// Whether a call of `def` is a panic, which Kani compiles to a failed assertion that ends the
/// path: the functions `RustcIntrinsicsPass` replaces with `panic_stub` (`is_panic_function`) and
/// the slicing error path that the `Panic` hook handles (`hooks.rs`).
fn is_panic_sink(tcx: TyCtxt, def: FnDef) -> bool {
    is_panic_function(&tcx, def.def_id()) || def.name() == "core::str::slice_error_fail"
}

/// Whether `place` goes through a field of a union: a write there converts its value into the
/// union's.
fn through_union_field(body: &MutableBody, place: &Place) -> bool {
    (0..place.projection.len()).any(|i| {
        matches!(place.projection[i], ProjectionElem::Field(..)) && {
            let base = Place { local: place.local, projection: place.projection[..i].to_vec() };
            base.ty(body.locals()).ok().is_some_and(|ty| {
                matches!(ty.kind(), TyKind::RigidTy(RigidTy::Adt(def, _))
                    if def.kind() == AdtKind::Union)
            })
        }
    })
}

/// Whether the aliasing checks instrument `instance`: Kani functions are not instrumented, nor
/// is any function of the aliasing model's module (its helpers and the monitor have no marker),
/// nor any function or method of the memory initialization checks' model (`is_mem_init_model`).
/// The body of an automatic harness is: it is the harness, so it starts the monitor, and the
/// references it passes to the function under verification need tags.
/// Nor is the function that registers and evaluates a loop invariant: the invariant is a
/// specification, evaluated in the aliasing checks' specification mode (`aliasing_spec`).
pub fn is_instrumented(instance: Instance) -> bool {
    is_automatic_harness(instance)
        || (KaniFunction::try_from(instance).is_err()
            && !is_aliasing_model(instance)
            && !is_mem_init_model(instance)
            && !is_loop_contract_register_fn(instance)
            && !is_loop_invariant_closure(instance))
}

/// Whether `instance` is the closure by which a function contract replaces a call to its function:
/// the closure that the contract macros bind to the name in the function's `replaced_with`
/// attribute, in the function's body. It runs for the calls of a function under
/// `#[kani::stub_verified]`, and for the re-entries of a recursive function under
/// `#[kani::proof_for_contract]` (`kani::internal::contract_check_mode`). The contract
/// transformation empties it where the harness does not use it.
///
/// Fails closed: if the closure lies in a function with a contract whose body cannot be read, it
/// counts as a replacement.
///
/// Only the attributes of the enclosing function are read. Contracts attach only to functions, and
/// rustc stores no attributes in crate metadata for anonymous constants (inline `const` blocks
/// included), so asking for them panics (`thread_local!` in `std` puts a closure in one).
///
/// Returns the function that owns the contract.
fn contract_replacement(tcx: TyCtxt, instance: Instance) -> Option<rustc_span::def_id::DefId> {
    contract_closure(tcx, instance, false)
}

/// The function whose contract machinery `instance` is part of: one of its contract closures
/// (check, replace, modifies wrapper, assert), or one of the helpers that the
/// contract macros define in its body (`kani_force_fn_once`, `kani_force_fn_once_with_args`,
/// `kani_register_contract`).
fn contract_machinery_owner(tcx: TyCtxt, instance: Instance) -> Option<rustc_span::def_id::DefId> {
    use rustc_hir::def::DefKind;
    if let Some(owner) = contract_closure(tcx, instance, true) {
        return Some(owner);
    }
    let InstanceKind::Item = instance.kind else { return None };
    let marker = crate::kani_middle::attributes::fn_marker(instance.def)?;
    if !matches!(
        marker.as_str(),
        "kani_force_fn_once" | "kani_force_fn_once_with_args" | "kani_register_contract"
    ) {
        return None;
    }
    let def_id = rustc_internal::internal(tcx, instance.def.def_id());
    let parent = tcx.opt_parent(def_id)?;
    matches!(tcx.def_kind(parent), DefKind::Fn | DefKind::AssocFn).then_some(parent)
}

/// `contract_replacement`, or with `any`, every contract closure of the function (not only the
/// replacement).
fn contract_closure(
    tcx: TyCtxt,
    instance: Instance,
    any: bool,
) -> Option<rustc_span::def_id::DefId> {
    contract_closure_named(tcx, instance, any, false)
}

/// Whether `instance` is the modifies wrapper of a function's contract: the closure that runs the
/// function's body in its proof, whose statements are the function's own.
fn is_modifies_wrapper(tcx: TyCtxt, instance: Instance) -> bool {
    contract_closure_named(tcx, instance, true, true).is_some()
}

/// If `instance` is the modifies wrapper of a function's contract (`is_modifies_wrapper`), the
/// fields of its environment that hold a reference to a whole argument of the function, each with
/// whether the reference is unique: in the proof of a footprint, the contract macros make the
/// wrapper capture each argument itself, through a reference to the local that holds it. A field
/// counts if rustc's capture analysis records it as a borrow, with no projection, of a parameter
/// binding of the function whose contract it is (`typeck_root_def_id`), and the borrow is an
/// immutable one (a shared reference) or a unique immutable one: the reference that rustc builds
/// for a closure that writes through an argument of reference type without assigning the
/// argument, whose binding is not `mut`. A mutable borrow (of a `mut` binding that the closure
/// assigns or borrows mutably) does not count, nor does a capture by value. The field's index is
/// the capture's (`closure_captures`, in the order of the environment's fields). Recognized by
/// construction, not by a name: the closure and its binding come from the macros' expansion, and
/// the binding that a field captures is a parameter of the function itself. Whether the
/// wrapper's body writes an argument through its field is checked on the body
/// (`capture_writes`), not taken from the borrow's kind.
fn whole_argument_captures(tcx: TyCtxt, instance: Instance) -> HashMap<usize, bool> {
    use rustc_hir::PatKind;
    use rustc_middle::hir::place::PlaceBase;
    use rustc_middle::ty::{BorrowKind, UpvarCapture};
    if !is_modifies_wrapper(tcx, instance) {
        return HashMap::new();
    }
    let TyKind::RigidTy(RigidTy::Closure(closure, _)) = instance.ty().kind() else {
        return HashMap::new();
    };
    let closure = rustc_internal::internal(tcx, closure.def_id());
    let (Some(closure), Some(item)) =
        (closure.as_local(), tcx.typeck_root_def_id(closure).as_local())
    else {
        return HashMap::new();
    };
    let params: HashSet<rustc_hir::HirId> = tcx
        .hir_body_owned_by(item)
        .params
        .iter()
        .filter_map(|param| match param.pat.kind {
            PatKind::Binding(_, binding, _, None) => Some(binding),
            _ => None,
        })
        .collect();
    tcx.closure_captures(closure)
        .iter()
        .enumerate()
        .filter(|(_, capture)| {
            capture.place.projections.is_empty()
                && matches!(capture.place.base, PlaceBase::Upvar(_))
                && params.contains(&capture.get_root_variable())
        })
        .filter_map(|(field, capture)| match capture.info.capture_kind {
            UpvarCapture::ByRef(BorrowKind::Immutable) => Some((field, false)),
            UpvarCapture::ByRef(BorrowKind::UniqueImmutable) => Some((field, true)),
            _ => None,
        })
        .collect()
}

/// The places of a contract's modifies wrapper that hold a reference to a whole argument of the
/// function (`arg_capture_places`).
#[derive(Clone, Default)]
struct ArgCaptures {
    /// The fields of the wrapper's environment, its first argument (by value), that hold one
    /// (`whole_argument_captures`) and through which no code of the wrapper writes the argument
    /// (`capture_writes`).
    fields: HashSet<usize>,
    /// Each local whose every assignment is a copy of one of those fields, with the field's place.
    copies: HashMap<Local, Place>,
    /// Each local whose every assignment copies a value from an argument through one of those
    /// fields or their copies, with the place as the environment names it
    /// (`through_arg_capture`): a pointer the body loads from an argument, without a cast or an
    /// offset. A use of its pointee is a use of the argument's (see `loop_roots`).
    loads: HashMap<Local, Place>,
}

/// The `ArgCaptures` of the modifies wrapper's `body`, from the fields of its environment that
/// hold a reference to a whole argument of the function (`fields`, each with whether the
/// reference is unique, see `whole_argument_captures`): those fields through which no code of
/// the body writes the argument (`capture_writes`), each local whose every assignment copies one
/// of them (`deref_copy`, which MIR uses to dereference a capture, or a plain copy) and whose own
/// memory is never borrowed, and each such local that copies a value from an argument through
/// them (`ArgCaptures::loads`).
fn arg_capture_places(body: &MutableBody, fields: HashMap<usize, bool>) -> ArgCaptures {
    if fields.is_empty() {
        return ArgCaptures::default();
    }
    let env: Local = 1;
    let is_capture = |place: &Place| {
        place.local == env
            && matches!(
                place.projection.as_slice(),
                [ProjectionElem::Field(field, _)] if fields.contains_key(field)
            )
    };
    // A write to the environment, or through it, or a borrow of its own memory (which a
    // closure's body does not make) rules out its fields.
    if env_written(body) {
        return ArgCaptures::default();
    }
    let copies = local_copies(body, |place| is_capture(place).then(|| place.clone()));
    let copies: HashMap<Local, Place> =
        copies.into_iter().filter_map(|(local, copy)| Some((local, copy?))).collect();
    let written = capture_writes(body, &fields, &copies);
    let kept = |place: &Place| {
        matches!(
            place.projection.as_slice(),
            [ProjectionElem::Field(field, _)] if !written.contains(field)
        )
    };
    let copies: HashMap<Local, Place> =
        copies.into_iter().filter(|(_, place)| kept(place)).collect();
    let fields: HashSet<usize> =
        fields.into_keys().filter(|field| !written.contains(field)).collect();
    let mut captures = ArgCaptures { fields, copies, loads: HashMap::new() };
    let no_mutated = HashSet::new();
    captures.loads = local_copies(body, |place| through_arg_capture(place, &captures, &no_mutated))
        .into_iter()
        .filter_map(|(local, load)| Some((local, load?)))
        .collect();
    captures
}

/// Whether a statement of the closure body `body` writes a place of its environment (its first
/// argument), or one that a field of it points to, or borrows the environment's own memory: an
/// assignment, a call's destination, an output of inline assembly, a `SetDiscriminant`, a
/// reference or a raw pointer to it.
fn env_written(body: &MutableBody) -> bool {
    let env: Local = 1;
    body.blocks().iter().any(|block| {
        block.statements.iter().any(|stmt| match &stmt.kind {
            StatementKind::Assign(lhs, rvalue) => {
                lhs.local == env
                    || matches!(rvalue, Rvalue::Ref(_, _, place) | Rvalue::AddressOf(_, place)
                        if place.local == env
                            && !place.projection.iter().any(|e| matches!(e, ProjectionElem::Deref)))
            }
            StatementKind::SetDiscriminant { place, .. } => place.local == env,
            _ => false,
        }) || match &block.terminator.kind {
            TerminatorKind::Call { destination, .. } => destination.local == env,
            TerminatorKind::InlineAsm { operands, .. } => operands
                .iter()
                .any(|operand| operand.out_place.as_ref().is_some_and(|place| place.local == env)),
            _ => false,
        }
    })
}

/// For each local of `body` that some statement writes or whose own memory some statement
/// borrows: the place that `source` gives for what every assignment to the whole local copies
/// (`deref_copy`, which MIR uses to dereference, or a plain copy), if it gives one, the same one
/// for every assignment; `None` once some other write of the local's own memory or a borrow of it
/// makes it anything else: another assignment, an assignment to a projection of it, a call's
/// destination, an output of inline assembly or a `SetDiscriminant`. A write through a pointer
/// the local holds (a place with a dereference) does not change the local.
fn local_copies(
    body: &MutableBody,
    source: impl Fn(&Place) -> Option<Place>,
) -> HashMap<Local, Option<Place>> {
    let mut copies: HashMap<Local, Option<Place>> = HashMap::new();
    let own = |place: &Place| !place.projection.iter().any(|e| matches!(e, ProjectionElem::Deref));
    let other = |place: &Place, copies: &mut HashMap<Local, Option<Place>>| {
        if own(place) {
            copies.insert(place.local, None);
        }
    };
    for block in body.blocks() {
        for stmt in &block.statements {
            match &stmt.kind {
                StatementKind::Assign(lhs, rvalue) => {
                    let copied = match rvalue {
                        Rvalue::CopyForDeref(place) | Rvalue::Use(Operand::Copy(place), _)
                            if lhs.projection.is_empty() =>
                        {
                            source(place)
                        }
                        _ => None,
                    };
                    match (copied, copies.get(&lhs.local)) {
                        (Some(place), None) => {
                            copies.insert(lhs.local, Some(place));
                        }
                        (Some(place), Some(Some(known))) if *known == place => {}
                        _ => other(lhs, &mut copies),
                    }
                    // A borrow of a local's own memory (not of what it points to).
                    if let Rvalue::Ref(_, _, place) | Rvalue::AddressOf(_, place) = rvalue {
                        other(place, &mut copies);
                    }
                }
                StatementKind::SetDiscriminant { place, .. } => other(place, &mut copies),
                _ => {}
            }
        }
        match &block.terminator.kind {
            TerminatorKind::Call { destination, .. } => other(destination, &mut copies),
            TerminatorKind::InlineAsm { operands, .. } => {
                for operand in operands {
                    if let Some(place) = &operand.out_place {
                        other(place, &mut copies);
                    }
                }
            }
            _ => {}
        }
    }
    copies
}

/// What a place of the modifies wrapper is, relative to a field of its environment that holds a
/// reference to a whole argument (`capture_place`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum CapturePlace {
    /// The field itself, or a local that copies it.
    Reference,
    /// The argument's own memory: the reference's pointee, with no dereference below it.
    Argument,
    /// Memory that a pointer in the argument points to.
    Below,
}

/// The field of the wrapper's environment that `place` reaches an argument through, directly
/// or through one of its `copies`, with what `place` is relative to it (`CapturePlace`).
fn capture_place(place: &Place, copies: &HashMap<Local, Place>) -> Option<(usize, CapturePlace)> {
    let env: Local = 1;
    let (field, rest) = match place.projection.as_slice() {
        [ProjectionElem::Field(field, _), rest @ ..] if place.local == env => (*field, rest),
        rest if place.local != env => match copies.get(&place.local)?.projection.as_slice() {
            [ProjectionElem::Field(field, _)] => (*field, rest),
            _ => return None,
        },
        _ => return None,
    };
    let kind = match rest {
        [ProjectionElem::Deref, below @ ..] => {
            if below.iter().any(|e| matches!(e, ProjectionElem::Deref)) {
                CapturePlace::Below
            } else {
                CapturePlace::Argument
            }
        }
        _ => CapturePlace::Reference,
    };
    Some((field, kind))
}

/// The fields among `fields` (the modifies wrapper's references to whole arguments, each with
/// whether it is unique, `whole_argument_captures`) through which the wrapper's `body` may write
/// the argument, which `arg_capture_places` leaves out. A loop's roots read an argument through
/// its field as the value that the argument has at the loop's head (`loop_roots`), which needs
/// that no code of the loop writes it. Through a shared reference, no code writes the argument
/// without undefined behavior, which the checks report; through a unique one, any pointer
/// derived from the reference may. So a field is left out if the argument's own memory, through
/// the field or one of its `copies`, is written, mutably borrowed or moved anywhere in the body;
/// and, for a unique reference, if the argument's memory is borrowed raw (but where nothing reads
/// the pointer: the macros' `let _ = &raw const x;`, see `capture_whole_arguments`), or if the
/// field or a local that copies it is used other than by those copies (`copies`, whose every
/// assignment copies the field) and through a dereference: a move or a copy of the reference
/// itself, which other code could write the argument through. Shared reborrows and reads of the
/// argument stay: no code writes through a shared reference without undefined behavior.
fn capture_writes(
    body: &MutableBody,
    fields: &HashMap<usize, bool>,
    copies: &HashMap<Local, Place>,
) -> HashSet<usize> {
    struct Mentions(HashMap<Local, usize>);
    impl MirVisitor for Mentions {
        fn visit_statement(&mut self, stmt: &Statement, location: Location) {
            if !matches!(stmt.kind, StatementKind::StorageLive(_) | StatementKind::StorageDead(_)) {
                self.super_statement(stmt, location);
            }
        }
        fn visit_var_debug_info(&mut self, _: &rustc_public::mir::VarDebugInfo) {}
        fn visit_local(&mut self, local: &Local, _: PlaceContext, _: Location) {
            *self.0.entry(*local).or_default() += 1;
        }
    }
    struct Scan<'a> {
        fields: &'a HashMap<usize, bool>,
        copies: &'a HashMap<Local, Place>,
        mentions: HashMap<Local, usize>,
        /// Whether the statement being visited is the assignment of one of the copies.
        copy_stmt: bool,
        /// The local that the statement being visited assigns as a whole, if any.
        dest: Option<Local>,
        written: HashSet<usize>,
    }
    impl Scan<'_> {
        /// The field of `place` if it is one of `kinds` relative to it (`capture_place`).
        fn field(&self, place: &Place, kinds: &[CapturePlace]) -> Option<usize> {
            capture_place(place, self.copies)
                .filter(|(field, kind)| self.fields.contains_key(field) && kinds.contains(kind))
                .map(|(field, _)| field)
        }
        fn unique(&self, field: usize) -> bool {
            self.fields.get(&field) == Some(&true)
        }
    }
    impl MirVisitor for Scan<'_> {
        fn visit_statement(&mut self, stmt: &Statement, location: Location) {
            (self.copy_stmt, self.dest) = match &stmt.kind {
                StatementKind::Assign(lhs, rvalue) if lhs.projection.is_empty() => (
                    matches!(
                        rvalue,
                        Rvalue::CopyForDeref(place) | Rvalue::Use(Operand::Copy(place), _)
                            if self.copies.get(&lhs.local) == Some(place)
                    ),
                    Some(lhs.local),
                ),
                _ => (false, None),
            };
            self.super_statement(stmt, location);
            (self.copy_stmt, self.dest) = (false, None);
        }
        fn visit_terminator(&mut self, term: &Terminator, location: Location) {
            (self.copy_stmt, self.dest) = (false, None);
            self.super_terminator(term, location);
        }
        fn visit_rvalue(&mut self, rvalue: &Rvalue, location: Location) {
            match rvalue {
                // A raw pointer to the argument (or to the reference): through a unique
                // reference, code may write the argument through it, unless nothing reads it.
                Rvalue::AddressOf(kind, place) => {
                    let unread = *kind == RawPtrKind::Const
                        && self.dest.is_some_and(|dest| self.mentions.get(&dest) == Some(&1));
                    if let Some(field) =
                        self.field(place, &[CapturePlace::Argument, CapturePlace::Reference])
                        && self.unique(field)
                        && !unread
                    {
                        self.written.insert(field);
                    }
                }
                // A copy of a unique reference that is not one of the copies.
                Rvalue::CopyForDeref(place) => {
                    if let Some(field) = self.field(place, &[CapturePlace::Reference])
                        && self.unique(field)
                        && !self.copy_stmt
                    {
                        self.written.insert(field);
                    }
                }
                _ => {}
            }
            self.super_rvalue(rvalue, location);
        }
        fn visit_operand(&mut self, operand: &Operand, location: Location) {
            match operand {
                Operand::Copy(place) | Operand::Move(place) => {
                    // A move of the argument.
                    if matches!(operand, Operand::Move(_))
                        && let Some(field) = self.field(place, &[CapturePlace::Argument])
                    {
                        self.written.insert(field);
                    }
                    // A move or copy of a unique reference, but by one of the copies.
                    if let Some(field) = self.field(place, &[CapturePlace::Reference])
                        && self.unique(field)
                        && !self.copy_stmt
                    {
                        self.written.insert(field);
                    }
                }
                _ => {}
            }
            self.super_operand(operand, location);
        }
        fn visit_place(&mut self, place: &Place, ptx: PlaceContext, _: Location) {
            // A write or a mutable borrow of the argument: an assignment, a call's destination,
            // an output of inline assembly, a `SetDiscriminant`, a drop, `&mut` or `&raw mut`.
            if ptx.is_mutating()
                && let Some(field) = self.field(place, &[CapturePlace::Argument])
            {
                self.written.insert(field);
            }
        }
    }
    let mut mentions = Mentions(HashMap::new());
    for block in body.blocks() {
        mentions.visit_basic_block(block);
    }
    let mut scan = Scan {
        fields,
        copies,
        mentions: mentions.0,
        copy_stmt: false,
        dest: None,
        written: HashSet::new(),
    };
    for block in body.blocks() {
        scan.visit_basic_block(block);
    }
    scan.written
}

/// If `ptr`, a place a tag is loaded from, is in an argument of a function that a loop of the
/// function's modifies wrapper reaches through the wrapper's reference to it (`ArgCaptures`):
/// the place as the environment names it, which the loop's head can evaluate. That
/// is a capture field of the environment, or a copy of one, dereferenced once, and below it no
/// dereference, enum variant or index; the loop does not change the environment directly (see
/// `loop_roots`).
fn through_arg_capture(
    ptr: &Place,
    captures: &ArgCaptures,
    mutated: &HashSet<Local>,
) -> Option<Place> {
    let env: Local = 1;
    if captures.fields.is_empty() || mutated.contains(&env) {
        return None;
    }
    // The capture field, and what is below the argument's local.
    let (mut projection, rest) = match ptr.projection.as_slice() {
        [field @ ProjectionElem::Field(index, _), ProjectionElem::Deref, rest @ ..]
            if ptr.local == env && captures.fields.contains(index) =>
        {
            (vec![field.clone()], rest)
        }
        [ProjectionElem::Deref, rest @ ..] if ptr.local != env => {
            (captures.copies.get(&ptr.local)?.projection.clone(), rest)
        }
        _ => return None,
    };
    if rest.iter().any(|e| {
        matches!(e, ProjectionElem::Deref | ProjectionElem::Downcast(_) | ProjectionElem::Index(_))
    }) {
        return None;
    }
    projection.push(ProjectionElem::Deref);
    projection.extend(rest.iter().cloned());
    Some(Place { local: env, projection })
}

/// `contract_closure`, or with `wrapper_only`, only the modifies wrapper.
fn contract_closure_named(
    tcx: TyCtxt,
    instance: Instance,
    any: bool,
    wrapper_only: bool,
) -> Option<rustc_span::def_id::DefId> {
    use rustc_hir::def::DefKind;
    use rustc_middle::mir::VarDebugInfoContents as Contents;
    use rustc_middle::ty::TyKind as InternalTyKind;
    let InstanceKind::Item = instance.kind else { return None };
    let TyKind::RigidTy(RigidTy::Closure(closure, _)) = instance.ty().kind() else { return None };
    let closure = rustc_internal::internal(tcx, closure.def_id());
    // Whether code comes from an expansion of Kani's contract macros, whose crate is recognized by
    // where the compiler loaded it from. Transparency (`any`) removes checks: it needs a closure
    // that the macros wrote, bound by a binding that they wrote. A closure of the function's own
    // code bound to one of the contract's names is neither, and keeps its entry retags: names are
    // what user code can write. A replacement (`any` false) is recognized by its name alone, which
    // fails closed (as a replaced call) for a closure of the function's own code with that name.
    let kani_written = |span: rustc_span::Span| {
        crate::kani_middle::attributes::from_kani_crate_expansion(tcx, span, &["kani_macros"])
    };
    if any && !kani_written(tcx.def_span(closure)) {
        return None;
    }
    // The contract macros bind the closures of a function's contract to names in its body or in
    // the closures there. `binder` is the body that binds this closure: its closest ancestor that
    // is not an anonymous constant (a closure built in an inline `const` block is bound outside it).
    let mut binder = tcx.opt_parent(closure)?;
    while tcx.def_kind(binder) == DefKind::AnonConst {
        binder = tcx.opt_parent(binder)?;
    }
    // The item that could own the contract: the closest ancestor of `binder` that is neither a
    // closure nor an anonymous constant.
    let mut item = binder;
    while matches!(tcx.def_kind(item), DefKind::Closure | DefKind::AnonConst) {
        item = tcx.opt_parent(item)?;
    }
    // Every other item kind (constants, statics, types, impls, ...) cannot carry a contract. From
    // here on `binder` is a function or a closure, so its MIR, if available, is `optimized_mir`'s.
    if !matches!(tcx.def_kind(item), DefKind::Fn | DefKind::AssocFn) {
        return None;
    }
    let attributes = KaniAttributes::for_item(tcx, item);
    if !attributes.has_contract() {
        return None;
    }
    // Without the contract's closure names or the binder's MIR, the closure cannot be told
    // apart from the function's own closures. A replacement (`any` false) is then assumed,
    // which fails closed (as a replaced call); transparency (`any`) is not, since removing the
    // entry retags of a closure of the function's body would fail open.
    let Some(contract) = attributes.contract_attributes() else {
        return (!any).then_some(item);
    };
    if !tcx.is_mir_available(binder) {
        return (!any).then_some(item);
    }
    let mir = tcx.optimized_mir(binder);
    let is_this_closure = |ty: rustc_middle::ty::Ty| match ty.kind() {
        InternalTyKind::Closure(def, _) => def == closure,
        _ => false,
    };
    let names = if wrapper_only {
        vec![contract.modifies_wrapper]
    } else if any {
        vec![
            contract.replaced_with,
            contract.checked_with,
            contract.modifies_wrapper,
            contract.asserted_with,
        ]
    } else {
        vec![contract.replaced_with]
    };
    mir.var_debug_info
        .iter()
        .any(|info| {
            names.contains(&info.name)
                && (!any || kani_written(info.source_info.span))
                && match &info.value {
                    Contents::Place(place) => is_this_closure(place.ty(&mir.local_decls, tcx).ty),
                    Contents::Const(constant) => is_this_closure(constant.ty()),
                }
        })
        .then_some(item)
}

/// Whether `instance` is the body of a loop invariant's closure, which `#[kani::loop_invariant]`
/// marks. It is a specification: instrumenting it, even if its instrumentation does nothing when
/// it runs (see `aliasing_spec`), would let CBMC's alias analysis for the loop's write set relate
/// the pointers of the invariant to those of the loop.
fn is_loop_invariant_closure(instance: Instance) -> bool {
    let InstanceKind::Item = instance.kind else { return false };
    instance
        .def
        .tool_attrs(&["kanitool".to_string(), "is_contract_generated".to_string()])
        .iter()
        .any(|attr| attr.as_str().contains("loop_invariant"))
}

/// The locals that hold a loop invariant's closure, references to it, and the values captured
/// into it. The invariant is a specification, which the loop contract transformation builds once
/// before the loop: the checks do not instrument these locals (building the closure is not part
/// of the program's execution, and checking its reborrows would perform accesses the program
/// does not), and the codegen keeps them hidden from CBMC, which would otherwise havoc them with
/// the loop's write set.
pub fn loop_invariant_locals(
    tcx: TyCtxt,
    blocks: &[rustc_public::mir::BasicBlock],
    locals: &[rustc_public::mir::LocalDecl],
) -> HashSet<Local> {
    let peel = |mut ty: Ty| {
        while let Some(pointee) = ty.kind().builtin_deref(true) {
            ty = pointee.ty;
        }
        ty
    };
    let closures: HashSet<Ty> = blocks
        .iter()
        .filter_map(|block| match &block.terminator.kind {
            TerminatorKind::Call { func, args, .. } => {
                let TyKind::RigidTy(RigidTy::FnDef(def, _)) = func.ty(locals).ok()?.kind() else {
                    return None;
                };
                (KaniAttributes::for_def_id(tcx, def.def_id()).fn_marker()
                    == Some(Symbol::intern("kani_register_loop_contract")))
                .then(|| args.first().and_then(|arg| arg.ty(locals).ok()).map(peel))
                .flatten()
            }
            _ => None,
        })
        .collect();
    if closures.is_empty() {
        return HashSet::new();
    }
    let mut spec: HashSet<Local> =
        (0..locals.len()).filter(|local| closures.contains(&peel(locals[*local].ty))).collect();
    for stmt in blocks.iter().flat_map(|block| &block.statements) {
        if let StatementKind::Assign(lhs, Rvalue::Aggregate(AggregateKind::Closure(..), ops)) =
            &stmt.kind
            && spec.contains(&lhs.local)
        {
            for op in ops {
                if let Operand::Copy(place) | Operand::Move(place) = op
                    && place.projection.is_empty()
                {
                    spec.insert(place.local);
                }
            }
        }
    }
    spec
}

/// The bindings of loop modifies clauses (`kani_loop_modifies`, see `loop_modifies_binding` in
/// `kani_macros`): tuples of pointers to the targets of a clause, built right before its loop. They
/// are not part of the program: codegen does not generate the assignment of the binding of a loop
/// (`rvalue_to_assign_targets`), so the tuple holds no pointers to retag, and Miri, which runs the
/// program without its loop contracts, never builds one.
///
/// A binding is recognized by where it comes from, an expansion of Kani's loop-contract macro
/// (`attributes::from_kani_expansion`), and not by its name alone: a local of the program can have the same name,
/// and Miri retags what is assigned to it.
fn loop_modifies_bindings(tcx: TyCtxt, body: &MutableBody) -> HashSet<Local> {
    body.var_debug_info()
        .iter()
        .filter(|info| {
            info.name == "kani_loop_modifies"
                && crate::kani_middle::attributes::from_kani_expansion(
                    tcx,
                    rustc_internal::internal(tcx, info.source_info.span),
                )
        })
        .filter_map(|info| info.local())
        .collect()
}

/// The temporaries that carry the targets of the loop modifies clauses (`bindings`) into them:
/// those that only a binding reads, directly or through other such temporaries. Each is
/// mentioned where it is assigned and where the binding, or the temporary it is moved into,
/// reads it. A target that the macros evaluate in a region (`kani_clause_start`,
/// `kani_clause_end`) reaches the binding through the region's value, a chain of such moves.
fn loop_modifies_temps(body: &MutableBody, bindings: &HashSet<Local>) -> HashSet<Local> {
    struct Mentions(HashMap<Local, usize>);
    impl MirVisitor for Mentions {
        fn visit_statement(&mut self, stmt: &Statement, location: Location) {
            if !matches!(stmt.kind, StatementKind::StorageLive(_) | StatementKind::StorageDead(_)) {
                self.super_statement(stmt, location);
            }
        }
        fn visit_var_debug_info(&mut self, _: &rustc_public::mir::VarDebugInfo) {}
        fn visit_local(&mut self, local: &Local, _: PlaceContext, _: Location) {
            *self.0.entry(*local).or_default() += 1;
        }
    }
    let mut temps: HashSet<Local> = HashSet::new();
    if bindings.is_empty() {
        return temps;
    }
    let mut mentions = Mentions(HashMap::new());
    for block in body.blocks() {
        mentions.visit_basic_block(block);
    }
    loop {
        let mut found = false;
        for stmt in body.blocks().iter().flat_map(|block| &block.statements) {
            let StatementKind::Assign(lhs, rvalue) = &stmt.kind else { continue };
            if !lhs.projection.is_empty() {
                continue;
            }
            let operands: Vec<&Operand> = if bindings.contains(&lhs.local) {
                match rvalue {
                    Rvalue::Aggregate(_, operands) => operands.iter().collect(),
                    Rvalue::Use(operand, _) => vec![operand],
                    _ => vec![],
                }
            } else if temps.contains(&lhs.local) {
                match rvalue {
                    Rvalue::Use(operand, _) => vec![operand],
                    _ => vec![],
                }
            } else {
                vec![]
            };
            for operand in operands {
                if let Operand::Copy(place) | Operand::Move(place) = operand
                    && place.projection.is_empty()
                    && mentions.0.get(&place.local) == Some(&2)
                    && !bindings.contains(&place.local)
                    && temps.insert(place.local)
                {
                    found = true;
                }
            }
        }
        if !found {
            return temps;
        }
    }
}

/// Whether the loop invariant `closure`, a local of `body`, calls a predicate of `kani::alias`
/// itself: only then do the checks evaluate it, with the predicates as clauses. Otherwise a
/// predicate that a function it calls evaluates fails as unsupported.
fn invariant_uses_alias(tcx: TyCtxt, body: &MutableBody, closure: Local) -> bool {
    let TyKind::RigidTy(RigidTy::Closure(def, args)) = body.locals()[closure].ty.kind() else {
        return false;
    };
    let Ok(instance) = Instance::resolve_closure(def, &args, ClosureKind::Fn) else {
        return false;
    };
    let Some(closure_body) = body_without_tail_calls(tcx, instance) else { return false };
    closure_body.blocks.iter().any(|block| {
        let TerminatorKind::Call { func, .. } = &block.terminator.kind else { return false };
        is_alias_predicate(closure_body.locals(), func)
    })
}

/// Whether `func`, the function a call calls, is a predicate of `kani::alias`.
fn is_alias_predicate(locals: &[rustc_public::mir::LocalDecl], func: &Operand) -> bool {
    let Ok(ty) = func.ty(locals) else { return false };
    let TyKind::RigidTy(RigidTy::FnDef(def, _)) = ty.kind() else { return false };
    matches!(
        KaniFunction::try_from(def),
        Ok(KaniFunction::Model(
            KaniModel::AliasUsableRd
                | KaniModel::AliasUsableWr
                | KaniModel::AliasOnPath
                | KaniModel::AliasAbove
                | KaniModel::AliasKnown
        ))
    )
}

/// Whether `instance` is the function that a loop head calls to register its contract.
fn is_loop_contract_register_fn(instance: Instance) -> bool {
    let InstanceKind::Item = instance.kind else { return false };
    crate::kani_middle::attributes::fn_marker(instance.def).as_deref()
        == Some("kani_register_loop_contract")
}

/// If `instance` is the body that `autoharness` generates to verify a function with a footprint,
/// the function's name. The harness has no `proof_for_contract` attribute, so its unit has no
/// footprint proof (`footprint_unit`): none of a proof's rules apply to it, among them the one
/// that fails a proof in which no execution runs the check. So it fails closed at its start
/// (`Instrumenter::run`). Its first generic argument is the function's type
/// (`get_all_automatic_harnesses`).
fn automatic_footprint_target(tcx: TyCtxt, instance: Instance) -> Option<String> {
    if !is_automatic_harness(instance) {
        return None;
    }
    let ty = instance.args().0.first()?.ty()?.kind();
    let (def, _) = ty.fn_def()?;
    KaniAttributes::for_def_id(tcx, def.def_id())
        .has_footprint()
        .then(|| crate::kani_middle::strip_local_crate_prefix(def.name()))
}

/// Whether `instance` is the body that `autoharness` generates to verify a function. It has no
/// `#[kani::proof]` attribute, so `is_harness` does not recognize it.
fn is_automatic_harness(instance: Instance) -> bool {
    KaniFunction::try_from(instance) == Ok(KaniFunction::Intrinsic(KaniIntrinsic::AutomaticHarness))
}

/// The name of the goto function of `instance`. The functions of the aliasing model get the
/// `__VERIFIER_` prefix, as the non-generic ones already do through `export_name`: CBMC's contract
/// instrumentation (DFCC) does not instrument functions with that prefix, nor, when it infers a
/// loop's write set, inline them. Inlining the generic ones (e.g. `aliasing_access::<T>`) gives
/// all their call sites the same parameter, which makes CBMC's alias analysis relate every pointer
/// the instrumentation passes to them.
pub fn goto_function_name(instance: Instance, aliasing_checks: bool) -> String {
    let name = instance.mangled_name();
    if aliasing_checks
        && (is_aliasing_model(instance) || is_size_model(instance))
        && !name.starts_with("__VERIFIER")
    {
        format!("__VERIFIER_kani_aliasing_{name}")
    } else {
        name
    }
}

/// Whether `instance` is one of Kani's models of the size and alignment of a pointee
/// (`checked_size_of_raw`, `checked_align_of_raw` and the models their bodies call), which the
/// aliasing model calls for unsized pointees. They write nothing and call only intrinsics, so
/// CBMC's contract instrumentation has nothing to track in them. Named like the aliasing model's
/// functions, they are left alone by it, as they must be when the model calls them: a function
/// that DFCC instruments, called from the model, which it does not, gets no write set, and
/// symbolic execution then stalls in DFCC's write-set code (for example on the size of a `dyn`
/// pointee that a function with a contract reborrows).
fn is_size_model(instance: Instance) -> bool {
    matches!(
        KaniFunction::try_from(instance),
        Ok(KaniFunction::Intrinsic(KaniIntrinsic::CheckedSizeOf | KaniIntrinsic::CheckedAlignOf))
            | Ok(KaniFunction::Model(
                KaniModel::SizeOfDynObject
                    | KaniModel::AlignOfDynObject
                    | KaniModel::SizeOfSliceObject
            ))
    )
}

/// Whether `instance` is a function of the watched-tag monitor's mask code (the module `watched_m`
/// of the aliasing model, `kani_aliasing_watched_monitor_m!`). The Verus proof covers every one of
/// them (`library/kani_core/verus/watched_impl_m.rs`), including that none of their arithmetic
/// overflows and no index is out of bounds, so the cost option `nocheck` drops Kani's checks of
/// those operations there.
pub fn is_watched_mask_model(instance: Instance) -> bool {
    if !is_aliasing_model(instance) {
        return false;
    }
    rustc_middle::ty::tls::with(|tcx| {
        let def_id = rustc_internal::internal(tcx, instance.def.def_id());
        tcx.def_path(def_id)
            .data
            .iter()
            .any(|item| item.data.get_opt_name().is_some_and(|name| name.as_str() == "watched_m"))
    })
}

/// Whether `instance` is a function of the aliasing model (its helpers and the monitor), which the
/// checks do not instrument. The model is identified by its definition, never by a name an
/// ordinary crate can also use: `instance` must be a function item defined in the module that
/// `kani_core::kani_aliasing!` generates (`is_aliasing_model_module`), directly or in a module
/// nested in it (the watched-tag monitors of `kani_aliasing_watched!`). Everything else is
/// instrumented: a user module that is also named `kani::aliasing` (it used to be skipped, a false
/// VERIFIED), a shim, or another function whose generic arguments name the model's types.
pub fn is_aliasing_model(instance: Instance) -> bool {
    use rustc_hir::def::DefKind;
    if !matches!(instance.kind, InstanceKind::Item) {
        return false;
    }
    // Some callers (the naming of goto functions in codegen) have no `TyCtxt` at hand; Kani's
    // passes and codegen run inside rustc's global context, so `tls::with` has one.
    rustc_middle::ty::tls::with(|tcx| {
        let def_id = rustc_internal::internal(tcx, instance.def.def_id());
        if tcx.def_kind(def_id) != DefKind::Fn {
            return false;
        }
        let mut parent = tcx.opt_parent(def_id);
        while let Some(module) = parent {
            if tcx.def_kind(module) != DefKind::Mod {
                return false;
            }
            if is_aliasing_model_module(tcx, module) {
                return true;
            }
            parent = tcx.opt_parent(module);
        }
        false
    })
}

/// Whether `instance` is a function of the memory initialization checks' model, the module that
/// `kani_core::kani_mem_init!` generates: a function defined directly in it, or a method of a type
/// it defines (the tracked state's `get`, `set`, `copy`, ...). The aliasing checks do not
/// instrument it: the model only reads and writes Kani's own state (the static marked
/// `KaniMemoryInitializationState` and the argument buffer of unions), never the program's
/// memory, and the program reaches it only through the instrumentation of `-Z uninit-checks`. Its
/// accesses to that state go through references the model makes itself, which have no tags, so
/// instrumenting it made every harness with both checks fail as unable to check them. The module
/// is identified as the aliasing model's is (`is_kani_model_module`).
pub fn is_mem_init_model(instance: Instance) -> bool {
    use rustc_hir::def::DefKind;
    if !matches!(instance.kind, InstanceKind::Item) {
        return false;
    }
    rustc_middle::ty::tls::with(|tcx| {
        let def_id = rustc_internal::internal(tcx, instance.def.def_id());
        let module = match tcx.def_kind(def_id) {
            DefKind::Fn => tcx.opt_parent(def_id),
            DefKind::AssocFn => tcx
                .opt_parent(def_id)
                .filter(|parent| matches!(tcx.def_kind(*parent), DefKind::Impl { .. }))
                .and_then(|implementation| tcx.opt_parent(implementation)),
            _ => None,
        };
        module.is_some_and(|module| {
            is_kani_model_module(tcx, module, "mem_init", "KaniMemoryInitializationState")
        })
    })
}

thread_local! {
    /// `is_kani_model_module`'s answers, by the module's `DefPathHash` (a definition's identity
    /// across sessions) and the model's name: codegen asks at every call of a model function.
    static MODEL_MODULES: std::cell::RefCell<
        HashMap<(rustc_span::def_id::DefPathHash, &'static str), bool>,
    > = Default::default();
}

/// Whether `module` is the module that `kani_core::kani_aliasing!` generates: `aliasing` at the
/// root of the Kani library (crate `kani`, `kani_lib!(kani)`), or `kani::aliasing` at the root of
/// `core` (`kani_lib!(core)`, when verifying the standard library), and it defines the monitor's
/// state, the static marked `KaniAliasingState`. A module of the same name in another crate, or one
/// that does not define that state, is not.
fn is_aliasing_model_module(tcx: TyCtxt, module: rustc_span::def_id::DefId) -> bool {
    is_kani_model_module(tcx, module, "aliasing", "KaniAliasingState")
}

/// Whether `module` is the module `name` that one of Kani's library macros generates: a module
/// that Kani defined (`attributes::kani_defined`: in the Kani library, `kani_lib!(kani)`, which
/// the compiler loaded from Kani's library directories, or by an expansion of `kani_core`'s macros,
/// as `kani_lib!(core)` defines it when the standard library is verified), at `name` or
/// `kani::name` below its crate's root, which defines the model's state, the static marked
/// `marker`. A module that user code wrote is not, whatever its name and its crate's name.
fn is_kani_model_module(
    tcx: TyCtxt,
    module: rustc_span::def_id::DefId,
    name: &'static str,
    marker: &str,
) -> bool {
    use rustc_hir::def::{DefKind, Res};
    let key = (tcx.def_path_hash(module), name);
    if let Some(known) = MODEL_MODULES.with(|cache| cache.borrow().get(&key).copied()) {
        return known;
    }
    let def_path = tcx.def_path(module).data;
    let at = |path: &[&str]| {
        def_path.len() == path.len()
            && def_path.iter().zip(path).all(|(segment, expected)| {
                segment.data.get_opt_name().is_some_and(|segment| segment.as_str() == *expected)
            })
    };
    let is_model = tcx.def_kind(module) == DefKind::Mod
        && crate::kani_middle::attributes::kani_defined(tcx, module)
        && (at(&[name]) || at(&["kani", name]))
        && {
            let children = match module.as_local() {
                Some(local) => tcx.module_children_local(local),
                None => tcx.module_children(module),
            };
            // The static itself, not a re-export of it.
            children.iter().any(|child| match child.res {
                Res::Def(DefKind::Static { .. }, id) if child.reexport_chain.is_empty() => {
                    let item = rustc_public::CrateItem(rustc_internal::stable(id));
                    crate::kani_middle::attributes::fn_marker(item).as_deref() == Some(marker)
                }
                _ => false,
            })
        };
    MODEL_MODULES.with(|cache| cache.borrow_mut().insert(key, is_model));
    is_model
}

/// Whether every value havoc of a contract's replacement `body` can produce every output of the
/// body that the checks of this run tell apart (`checks`): the result (`kani::any_modifies`, which
/// `AnyModifiesPass` makes `kani::any` or, for raw pointers, `any_raw`) and each `modifies` target
/// (`kani::internal::write_any`, made `write_any_slim`, `write_any_slice` or `write_any_str`). A
/// havoc that cannot produce the body's output makes the postcondition's assumption cut the
/// executions that reach the call, and hides from the caller values the body returns or leaves.
/// A body can leave any byte pattern in a `modifies` target (a write through a cast pointer),
/// which is no undefined behavior, and a caller can read it back as bytes, so a target's havoc
/// counts only for a type whose every byte pattern is valid (`havoc_complete` with `any_bytes`),
/// in every mode. For the result, every value of its type is enough without checks of values,
/// where the footprint's proof checks that the body returns one (`Action::FpResultValid`), which
/// needs the checks to tell the type's values (`value_check` not `Unknown`); with valid-value
/// checks only every byte pattern is. With initialization checks, a body can leave uninitialized
/// bytes, which no havoc produces, so no havoc counts. Fails closed on a call it cannot resolve.
fn stub_havoc_complete(tcx: TyCtxt, body: &Body, checks: ValueChecks) -> bool {
    body.blocks.iter().all(|block| {
        let TerminatorKind::Call { func, .. } = &block.terminator.kind else { return true };
        let Ok(fn_ty) = func.ty(body.locals()) else { return true };
        let TyKind::RigidTy(RigidTy::FnDef(def, args)) = fn_ty.kind() else { return true };
        let ty = args.0.first().and_then(|arg| arg.ty()).copied();
        match KaniFunction::try_from(def) {
            // Any thin raw pointer: every byte pattern of one is valid.
            Ok(
                KaniFunction::Hook(KaniHook::AnyRaw) | KaniFunction::Model(KaniModel::WriteAnyRaw),
            ) => !checks.uninit,
            // The result.
            Ok(
                KaniFunction::Model(KaniModel::Any)
                | KaniFunction::Intrinsic(KaniIntrinsic::AnyModifies),
            ) => {
                !checks.uninit
                    && ty.is_some_and(|ty| {
                        havoc_complete(tcx, ty, checks.valid, 0)
                            && value_check(tcx, ty, false) != ValueCheck::Unknown
                    })
            }
            // A `modifies` target: every byte pattern, in every mode.
            Ok(
                KaniFunction::Model(KaniModel::WriteAnySlim | KaniModel::WriteAnySlice)
                | KaniFunction::Intrinsic(KaniIntrinsic::WriteAny),
            ) => !checks.uninit && ty.is_some_and(|ty| havoc_complete(tcx, ty, true, 0)),
            Ok(KaniFunction::Model(KaniModel::WriteAnyStr)) => false,
            _ => true,
        }
    })
}

/// Whether a call of `def` with the type argument `ty` is the release of a `frees` argument that
/// a footprint stub's tail makes (`::core::mem::drop` of the saved `Box`): `core::mem::drop` of a
/// `Box<T>` of the global allocator whose `T` is sized and needs no drop, the sources the lowering
/// of `frees` items accepts (`footprint_actions`), whose drop glue only deallocates.
fn is_frees_release(tcx: TyCtxt, def: FnDef, ty: Option<Ty>) -> bool {
    let Some(ty) = ty else { return false };
    if !matches!(def.name().as_str(), "core::mem::drop" | "std::mem::drop") {
        return false;
    }
    let kind = ty.kind();
    let Some(RigidTy::Adt(adt, args)) = kind.rigid() else { return false };
    if !adt.is_box() {
        return false;
    }
    let Some(pointee) = args.0.first().and_then(|arg| arg.ty()) else { return false };
    let internal = rustc_internal::internal(tcx, ty);
    let pointee = rustc_internal::internal(tcx, *pointee);
    let env = TypingEnv::fully_monomorphized();
    internal.is_box_global(tcx) && pointee.is_sized(tcx, env) && !pointee.needs_drop(tcx, env)
}

/// What a footprint function has, in its body or a function it may call, that no stub theorem
/// covers together with the items of the ungated mode's lifted classes (`fp_combination`).
const FP_COMBINED_LOOP: u8 = 1;
const FP_COMBINED_ALIAS: u8 = 2;
const FP_COMBINED_RECURSION: u8 = 4;
/// A call that the scan cannot follow, which may reach any of them.
const FP_COMBINED_UNKNOWN: u8 = 8;
/// Their names, for the gate's message (`fp_combined_gate_msg`).
const FP_COMBINED_NAMES: [(u8, &str); 4] = [
    (FP_COMBINED_LOOP, "a loop with a contract"),
    (FP_COMBINED_ALIAS, "a `kani::alias` predicate"),
    (FP_COMBINED_RECURSION, "recursion"),
    (FP_COMBINED_UNKNOWN, "a call that the checks cannot follow, such as one through a pointer"),
];
/// The most bodies `fp_combined_features` reads before it answers that it found everything.
const MAX_COMBINED_SCAN_BODIES: usize = 4096;
/// The unit of a `frees` item (`FP_UNIT_FREE` of the library) and the kinds of a stub's keep that
/// keep the tag of another pointer (`KIND_SAME_SRC` and `KIND_SAME_RET` of the macros).
const FP_ITEM_UNIT_FREE: u8 = 4;
const FP_KEEP_KIND_SAME_SRC: u8 = 2;
const FP_KEEP_KIND_SAME_RET: u8 = 3;

/// Whether `start`, the function of a footprint, or a function it may call, has a loop with a
/// contract (the registration of its invariant, `FP_COMBINED_LOOP`) or calls a `kani::alias`
/// predicate (`FP_COMBINED_ALIAS`), including in the invariants, which are closures that the
/// registration of each loop takes. A call that the scan cannot follow (through a function pointer
/// or a `dyn` method, or that does not resolve), an explicit tail call, and a scan of more than
/// `MAX_COMBINED_SCAN_BODIES` bodies may reach any of them (`FP_COMBINED_UNKNOWN`).
fn fp_combined_features(tcx: TyCtxt, start: Instance) -> u8 {
    let mut found = 0;
    let mut seen: HashSet<Instance> = HashSet::new();
    let mut work = vec![start];
    while let Some(instance) = work.pop() {
        if !seen.insert(instance) {
            continue;
        }
        if seen.len() > MAX_COMBINED_SCAN_BODIES {
            return found | FP_COMBINED_UNKNOWN;
        }
        if is_loop_contract_register_fn(instance) {
            found |= FP_COMBINED_LOOP;
            work.extend(instance.args().0.iter().filter_map(
                |arg| match arg.ty()?.kind().rigid()? {
                    RigidTy::Closure(def, args) => {
                        Instance::resolve_closure(*def, args, ClosureKind::Fn).ok()
                    }
                    _ => None,
                },
            ));
            continue;
        }
        match KaniFunction::try_from(instance) {
            Ok(KaniFunction::Model(KaniModel::AliasUsableRd | KaniModel::AliasUsableWr)) => {
                found |= FP_COMBINED_ALIAS;
                continue;
            }
            Ok(KaniFunction::Hook(_) | KaniFunction::Intrinsic(_)) => continue,
            _ => {}
        }
        if instance.is_foreign_item() {
            continue;
        }
        if !matches!(instance.kind, InstanceKind::Item | InstanceKind::Shim)
            || has_explicit_tail_call(tcx, instance)
        {
            return found | FP_COMBINED_UNKNOWN;
        }
        let Some(body) = instance.body() else { continue };
        for block in &body.blocks {
            match &block.terminator.kind {
                TerminatorKind::Call { func, .. } => {
                    match func.ty(body.locals()).ok().and_then(|ty| ty.kind().rigid().cloned()) {
                        Some(RigidTy::FnDef(def, _)) if def.as_intrinsic().is_some() => {}
                        Some(RigidTy::FnDef(def, args)) => match Instance::resolve(def, &args) {
                            Ok(callee) => work.push(callee),
                            Err(_) => return found | FP_COMBINED_UNKNOWN,
                        },
                        _ => return found | FP_COMBINED_UNKNOWN,
                    }
                }
                TerminatorKind::Drop { place, .. } => match place.ty(body.locals()) {
                    Ok(ty) => work.push(Instance::resolve_drop_in_place(ty)),
                    Err(_) => return found | FP_COMBINED_UNKNOWN,
                },
                _ => {}
            }
        }
    }
    found
}

/// Whether `owner`, the function of a footprint, or a function it may call or drop, makes a call
/// that the checks cannot follow (`FP_COMBINED_UNKNOWN` of `fp_combined_features`): through a
/// function pointer, also inside the shims of `<fn(..) as Fn*>`, of a `dyn` method or the drop of
/// a trait object, an explicit tail call, or one past the scan's limit. The search for recursion
/// (`find_reentry_path`) adds no edge for such a call, which may reach the function again, and the
/// function's proof covers no caller whose call makes it: Kani's harnesses cannot generate a
/// function pointer, so a proof verifies only with runs that never call through one. Such a stub
/// counts as one of a function that may call itself (`FpStub::owner_recursive`).
fn fp_call_unresolved(tcx: TyCtxt, owner: Instance) -> bool {
    fp_combined_features(tcx, owner) & FP_COMBINED_UNKNOWN != 0
}

/// The kinds of the items of the ungated mode's lifted classes among a stub's actions, as the bits
/// of the exclusion list's names (`FP_EXCLUSIONS`): a static source (1), a `frees` item (2), and
/// keeps (4), with a `same(src)` keep (16) or a `same(ret...)` keep (32) by the stub keep's kind.
fn fp_lifted_kinds<'a>(actions: impl Iterator<Item = &'a Action>) -> u16 {
    actions.fold(0, |kinds, action| {
        kinds
            | match action {
                Action::FpItem { static_source, unit, .. } => {
                    (if *static_source { 1 } else { 0 })
                        | (if *unit == FP_ITEM_UNIT_FREE { 2 } else { 0 })
                }
                Action::FpKeep { kind, .. } => {
                    4 | match *kind {
                        FP_KEEP_KIND_SAME_SRC => 16,
                        FP_KEEP_KIND_SAME_RET => 32,
                        _ => 0,
                    }
                }
                _ => 0,
            }
    })
}

/// What `stub`'s function has that no stub theorem covers together with its items of the lifted
/// classes (`FP_COMBINED_*`), or 0 if it has no such item: the stub then keeps its gate.
fn fp_combination(stub: &FpStub) -> u8 {
    if stub.lifted_kinds == 0 {
        return 0;
    }
    // A call that the checks cannot follow also makes the stub's function count as recursive
    // (`fp_call_unresolved`): the message then names that call, not recursion.
    let recursive = stub.owner_recursive && stub.owner_combined & FP_COMBINED_UNKNOWN == 0;
    stub.owner_combined | if recursive { FP_COMBINED_RECURSION } else { 0 }
}

/// The gate's message for a stub whose items of the lifted classes (`kinds`, the bits of
/// `FP_EXCLUSIONS`) meet what no stub theorem covers together with them (`features`).
fn fp_combined_gate_msg(kinds: u16, features: u8) -> String {
    fn list(names: Vec<&str>) -> String {
        match names.split_last() {
            Some((last, [])) => last.to_string(),
            Some((last, rest)) => format!("{} and {last}", rest.join(", ")),
            None => "an item the ungated mode lifted".to_string(),
        }
    }
    let kinds = list(
        FP_EXCLUSIONS.iter().filter(|(bit, _)| kinds & bit != 0).map(|(_, name)| *name).collect(),
    );
    let features = list(
        FP_COMBINED_NAMES
            .iter()
            .filter(|(bit, _)| features & bit != 0)
            .map(|(_, name)| *name)
            .collect(),
    );
    format!(
        "Footprint stub used: the aliasing checks rely on a function's footprint here, and the \
         ungated mode does not lift the gate of a footprint with {kinds} in a function with \
         {features} (in its body or a function it calls), whose stubs are not proved sound yet \
         (the footprint gate)"
    )
}

/// Whether the clauses of a contract's replacement `body` (a footprint stub) may cut or change
/// the caller's executions, which the real program, which never runs them, would not see: its
/// preconditions, postconditions, and everything they call or drop, transitively, may
/// - reach `kani::assume`, other than the stub's own assumption of its postconditions (a call of
///   `kani::internal::assume_postcondition` that the contract macros wrote in the replacement
///   itself, `from_kani_macros`), or a value havoc of a type whose havoc is not complete
///   (`havoc_complete`, as `stub_havoc_complete` judges the stub's own havocs);
/// - write memory outside the frames of the functions the walk visits (a static, the caller's
///   memory, or memory a callee allocated), as `ClauseFrame` tracks the pointers into those
///   frames: a precondition that sets a static changes the caller's later execution;
/// - call a function through a pointer or a vtable, a function outside Rust (a foreign function,
///   among them the C functions that CBMC or Kani models, such as `memset`), or one without a
///   body, run inline assembly, or need more than 4096 functions to walk;
/// - run a loop with a contract (a call of `kani_register_loop_contract`): the contract assumes
///   that the loop exits, so where the loop does not exit, the clause cuts the caller's
///   executions, which the real program goes on with.
///
/// The stub soundness proof requires that the clauses do none of these: they have no effect, and
/// they terminate (a loop without a contract that does not exit fails Kani's unwinding check).
fn stub_clause_effects(tcx: TyCtxt, body: &Body) -> bool {
    const LIMIT: usize = 4096;
    let mut visited: HashSet<(String, u64)> = HashSet::new();
    // Each body with the arguments that point only into the frames the walk visits (bit `i` for
    // argument `i + 1`), and whether it is the replacement itself.
    let mut work: Vec<(Body, u64, bool)> = vec![(body.clone(), 0, true)];
    while let Some((body, args_mask, root)) = work.pop() {
        let frame = ClauseFrame::new(&body, args_mask);
        for block in &body.blocks {
            for stmt in &block.statements {
                match &stmt.kind {
                    StatementKind::Assign(place, _)
                    | StatementKind::SetDiscriminant { place, .. } => {
                        if !frame.write_is_local(place) {
                            return true;
                        }
                    }
                    StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(copy))
                        if !frame.operand_is_local(&copy.dst) =>
                    {
                        return true;
                    }
                    // No write, or one into the frames (a copy into a local place). Kani checks the
                    // condition of an `assume` intrinsic: a failure, not a cut.
                    StatementKind::Intrinsic(
                        NonDivergingIntrinsic::CopyNonOverlapping(_)
                        | NonDivergingIntrinsic::Assume(_),
                    )
                    | StatementKind::FakeRead(..)
                    | StatementKind::StorageLive(_)
                    | StatementKind::StorageDead(_)
                    | StatementKind::StorageAlloc(_)
                    | StatementKind::PlaceMention(_)
                    | StatementKind::AscribeUserType { .. }
                    | StatementKind::Coverage(_)
                    | StatementKind::ConstEvalCounter
                    | StatementKind::Nop => {}
                }
            }
            let (callee, callee_mask) = match &block.terminator.kind {
                TerminatorKind::Call { func, args, destination, .. } => {
                    if !frame.write_is_local(destination) {
                        return true;
                    }
                    let Some(RigidTy::FnDef(def, fn_args)) =
                        func.ty(body.locals()).ok().and_then(|ty| ty.kind().rigid().cloned())
                    else {
                        return true;
                    };
                    let local_args = args
                        .iter()
                        .enumerate()
                        .filter(|(_, arg)| frame.operand_is_local(arg))
                        .fold(0u64, |mask, (index, _)| mask | (1u64 << index.min(63)));
                    // A Rust intrinsic that Kani models is generated by the backend: none assumes,
                    // and those that may write write through their pointer arguments. One that it
                    // does not model runs its fallback body, Rust code that may call what it is
                    // passed (`contract_check_requires` calls its closure): walked below.
                    if let Some(intrinsic) = def.as_intrinsic() {
                        let Some(fallback) = intrinsic_fallback(def, &fn_args) else {
                            return true;
                        };
                        if fallback.is_none() {
                            if !NON_WRITING_INTRINSICS.contains(&intrinsic.fn_name().as_str())
                                && args.iter().enumerate().any(|(index, arg)| {
                                    arg.ty(body.locals()).is_ok_and(is_pointer)
                                        && local_args & (1u64 << index.min(63)) == 0
                                })
                            {
                                return true;
                            }
                            continue;
                        }
                    }
                    let ty = fn_args.0.first().and_then(|arg| arg.ty()).copied();
                    let span = block.terminator.source_info.span;
                    // The stub's release of a `frees` argument, which the contract macros wrote in
                    // the replacement itself (`stub_tail`: `drop` of the saved `Box`): no clause,
                    // but the deallocation the footprint declares, which the stub's replay of the
                    // item checks (`theorem_stub_sound_d`'s release). Its drop glue frees the
                    // allocation of a `Box` of the global allocator whose pointee is sized and
                    // needs no drop (the only `frees` source the lowering accepts), through
                    // `__rust_dealloc` alone, Kani's C model, whose only assumptions follow the
                    // assertions of the same conditions: a failure is reported, not a silent cut.
                    if root && from_kani_macros(tcx, span) && is_frees_release(tcx, def, ty) {
                        continue;
                    }
                    match KaniFunction::try_from(def) {
                        Ok(KaniFunction::Hook(KaniHook::Assume)) => return true,
                        // The stub's own assumption of its postconditions, and nothing that user
                        // code calls by that name.
                        Ok(KaniFunction::Model(KaniModel::AssumePostcondition)) => {
                            if root && from_kani_macros(tcx, span) {
                                continue;
                            }
                            return true;
                        }
                        Ok(KaniFunction::Hook(KaniHook::AnyRaw)) => continue,
                        Ok(KaniFunction::Model(KaniModel::Any)) => {
                            if ty.is_some_and(|ty| havoc_complete(tcx, ty, false, 0)) {
                                continue;
                            }
                            return true;
                        }
                        // The value havocs write through their pointer: only the replacement's
                        // own, which the contract macros wrote, and only of complete types.
                        Ok(
                            KaniFunction::Model(KaniModel::WriteAnySlim | KaniModel::WriteAnySlice)
                            | KaniFunction::Intrinsic(
                                KaniIntrinsic::AnyModifies | KaniIntrinsic::WriteAny,
                            ),
                        ) => {
                            if root
                                && from_kani_macros(tcx, span)
                                && ty.is_some_and(|ty| havoc_complete(tcx, ty, false, 0))
                            {
                                continue;
                            }
                            return true;
                        }
                        // The replacement's own havoc of a target of thin raw pointers
                        // (`write_any_raw`, every bit pattern of the pointers, as `AnyRaw` gives a
                        // result), which a `stores` place needs: only where the contract macros
                        // wrote it.
                        Ok(KaniFunction::Model(KaniModel::WriteAnyRaw)) => {
                            if root && from_kani_macros(tcx, span) {
                                continue;
                            }
                            return true;
                        }
                        Ok(KaniFunction::Model(KaniModel::WriteAnyStr)) => return true,
                        // Kani's own bookkeeping of contract clauses (their depth, the panic
                        // clauses), in statics of Kani's, not of the program; the bracket of a
                        // clause only where the contract macros wrote it.
                        Ok(KaniFunction::Model(
                            KaniModel::EnterContractClause
                            | KaniModel::ExitContractClause
                            | KaniModel::InContractClause
                            | KaniModel::SetPanicsOnlyIf
                            | KaniModel::SetPanicsIf,
                        )) => continue,
                        Ok(KaniFunction::Model(KaniModel::EnterContractClauseGuard)) => {
                            if from_kani_macros(tcx, span) {
                                continue;
                            }
                            return true;
                        }
                        // Kani's other hooks and intrinsics count as effects unless they are
                        // known to neither assume nor write (`clause_hook_pure`,
                        // `clause_intrinsic_pure`); its models are ordinary code, walked below.
                        Ok(KaniFunction::Hook(hook)) => {
                            if clause_hook_pure(hook) {
                                continue;
                            }
                            return true;
                        }
                        Ok(KaniFunction::Intrinsic(intrinsic)) => {
                            if clause_intrinsic_pure(intrinsic) {
                                continue;
                            }
                            return true;
                        }
                        _ => {}
                    }
                    let Ok(callee) = Instance::resolve(def, &fn_args) else { return true };
                    // A loop with a contract (`#[kani::loop_invariant]`): its contract assumes that
                    // the loop exits, so a clause whose loop does not exit in some state would cut
                    // the caller's executions in that state.
                    if is_loop_contract_register_fn(callee) {
                        return true;
                    }
                    (callee, local_args)
                }
                TerminatorKind::Drop { place, .. } => {
                    let Ok(ty) = place.ty(body.locals()) else { return true };
                    // Drop glue gets a pointer to the dropped place.
                    let mask = if frame.write_is_local(place) { 1 } else { 0 };
                    (Instance::resolve_drop_in_place(ty), mask)
                }
                TerminatorKind::InlineAsm { .. } => return true,
                // Control flow, and what Kani reports as a failure where it runs (an `Assert` whose
                // condition fails, an unreachable block, the unwinding edges): no write and no
                // execution cut without a report.
                TerminatorKind::Goto { .. }
                | TerminatorKind::SwitchInt { .. }
                | TerminatorKind::Resume
                | TerminatorKind::Abort
                | TerminatorKind::Return
                | TerminatorKind::Unreachable
                | TerminatorKind::Assert { .. } => continue,
            };
            // A function outside Rust (a foreign function, or a C function that CBMC or Kani
            // models, such as `memset`) may write any memory it is passed or names, and may
            // assume: the walk cannot see what it does.
            if callee.is_foreign_item() {
                return true;
            }
            // An intrinsic reaches here only where Kani runs its fallback body.
            if !matches!(
                callee.kind,
                InstanceKind::Item | InstanceKind::Shim | InstanceKind::Intrinsic
            ) {
                return true;
            }
            if !visited.insert((callee.mangled_name(), callee_mask)) {
                continue;
            }
            if visited.len() > LIMIT {
                return true;
            }
            // A body that rustc_public cannot convert (an explicit tail call): codegen reports it.
            if has_explicit_tail_call(tcx, callee) {
                return true;
            }
            // Nor can it see a function without a body.
            let Some(callee_body) = callee.body() else { return true };
            work.push((callee_body, callee_mask, false));
        }
    }
    false
}

/// Whether the code that evaluates a clause of a loop contract in `body` may cut or change the
/// executions of the function, which the program, which never evaluates its clauses, would not
/// see: CBMC evaluates the invariant's closure where the loop starts, after it havocs the loop's
/// targets and where each iteration ends, and the function itself runs the code between the
/// markers of the region of a `loop_modifies` target, a `loop_decreases` measure, an argument of
/// `on_entry` or `prev`, or the check of the invariant of a loop with `prev` (`kani_clause_start`
/// and `kani_clause_end`, see `clause_exits`). Kani turns off CBMC's check of the side effects of
/// loop contracts (`--disable-loop-contracts-side-effect-check`), so this is the only one.
/// - The invariant's closure is walked as a stub's clauses are (`stub_clause_effects`): a write
///   outside the frames it visits (a captured variable among them), `kani::assume`, a call of a
///   foreign function (a C function such as `memset`, or an allocation), of one without a body or
///   through a pointer, inline assembly, a loop with a contract; a closure that is not `Fn` (one
///   that changes what it captures) is an effect too.
/// - In a region, a write is an effect unless it goes, without a dereference, to a local that only
///   regions write (`fresh`): their own temporaries and values, not a variable of the program.
///   Each call and drop is walked as the closure's calls are, with no pointer argument known to
///   point into a frame; a panic is no effect (Kani reports it as a failure).
fn loop_contract_effects(tcx: TyCtxt, body: &MutableBody) -> bool {
    use crate::kani_middle::clause_exits::{CLAUSE_KINDS, END, START, successors};
    let marker = |func: &Operand| {
        fn_def(body, func).and_then(|(def, _)| {
            KaniAttributes::for_def_id(tcx, def.def_id()).fn_marker().map(|m| m.to_string())
        })
    };
    // The invariants: the closure that each register call evaluates, passed by reference.
    for block in body.blocks() {
        let TerminatorKind::Call { func, args, .. } = &block.terminator.kind else { continue };
        if marker(func).as_deref() != Some("kani_register_loop_contract") {
            continue;
        }
        let Some(Ok(mut ty)) = args.first().map(|arg| arg.ty(body.locals())) else { return true };
        while let Some(deref) = ty.kind().builtin_deref(true) {
            ty = deref.ty;
        }
        let TyKind::RigidTy(RigidTy::Closure(def, closure_args)) = ty.kind() else { return true };
        let Ok(instance) = Instance::resolve_closure(def, &closure_args, ClosureKind::Fn) else {
            return true;
        };
        let Some(mut closure_body) = body_without_tail_calls(tcx, instance) else { return true };
        // The predicates of `kani::alias` that the invariant calls itself are the invariant's
        // own: the checks evaluate them as its clauses, which check them where the contract checks
        // the invariant and assume them where it assumes it (`invariant_uses_alias`). Elsewhere
        // they fail as unsupported.
        let locals = closure_body.locals().to_vec();
        for block in closure_body.blocks.iter_mut() {
            if let TerminatorKind::Call { func, target: Some(target), .. } = &block.terminator.kind
                && is_alias_predicate(&locals, func)
            {
                block.terminator.kind = TerminatorKind::Goto { target: *target };
            }
        }
        if stub_clause_effects(tcx, &closure_body) {
            return true;
        }
    }
    // The regions of loop clauses: from the block after each start, up to the blocks that end
    // it (whose statements are in it), as `clause_exits` finds them.
    let blocks = body.blocks();
    let region_id = |args: &[Operand]| match args.first() {
        Some(Operand::Constant(constant)) => constant.const_.eval_target_usize().ok(),
        _ => None,
    };
    let mut starts = vec![];
    let mut ends: HashMap<u64, Vec<usize>> = HashMap::new();
    for (index, block) in blocks.iter().enumerate() {
        let TerminatorKind::Call { func, args, target, .. } = &block.terminator.kind else {
            continue;
        };
        match marker(func).as_deref() {
            Some(name) if name == START => match (region_id(args), target) {
                (Some(id), Some(target)) => starts.push((id, *target)),
                _ => return true,
            },
            Some(name) if name == END => match region_id(args) {
                Some(id) => ends.entry(id).or_default().push(index),
                None => return true,
            },
            _ => {}
        }
    }
    // The blocks of every region: whose statements are in one (`stmts`), and whose terminators
    // are (`terms`; an end's is the marker).
    let mut stmts = vec![false; blocks.len()];
    let mut terms = vec![false; blocks.len()];
    for (id, first) in starts {
        // The targets of a function contract's `modifies` clause are no loop's.
        if id % CLAUSE_KINDS == 0 {
            continue;
        }
        let region_ends = ends.get(&id).cloned().unwrap_or_default();
        let mut in_region = vec![false; blocks.len()];
        let mut queue = vec![first];
        while let Some(index) = queue.pop() {
            if region_ends.contains(&index) || in_region[index] {
                continue;
            }
            in_region[index] = true;
            queue.extend(successors(&blocks[index].terminator.kind));
        }
        for index in 0..blocks.len() {
            terms[index] |= in_region[index];
            stmts[index] |= in_region[index] || region_ends.contains(&index);
        }
    }
    region_effects(tcx, body, &stmts, &terms)
}

/// Whether `body` has a loop with a contract: a call of the register of a loop's contract, or the
/// region of a loop clause (`kani_clause_start` of a kind other than a function contract's
/// `modifies`).
fn loop_contract_present(tcx: TyCtxt, body: &MutableBody) -> bool {
    use crate::kani_middle::clause_exits::{CLAUSE_KINDS, START};
    body.blocks().iter().any(|block| {
        let TerminatorKind::Call { func, args, .. } = &block.terminator.kind else { return false };
        let Some((def, _)) = fn_def(body, func) else { return false };
        match KaniAttributes::for_def_id(tcx, def.def_id()).fn_marker() {
            Some(marker) if marker.as_str() == "kani_register_loop_contract" => true,
            Some(marker) if marker.as_str() == START => match args.first() {
                Some(Operand::Constant(constant)) => {
                    constant.const_.eval_target_usize().is_ok_and(|id| id % CLAUSE_KINDS != 0)
                }
                _ => true,
            },
            _ => false,
        }
    })
}

/// Whether one call or drop of `body` (`terminator`, in a region of clause code: `region_effects`,
/// `footprint_clause_effects`) may have an effect: the clause walk (`stub_clause_effects`) of it
/// alone, in a body of its own with the function's locals, where no pointer argument counts as
/// pointing into a frame the walk visits. A panic is no effect: Kani reports it as a failure.
fn clause_call_effects(tcx: TyCtxt, body: &MutableBody, terminator: &Terminator) -> bool {
    let source_info = terminator.source_info.clone();
    let span = source_info.span;
    let kind = match &terminator.kind {
        // A panic, which Kani reports as a failure (the check of the invariant of a loop with
        // `prev` is an `assert!`).
        TerminatorKind::Call { func, .. }
            if fn_def(body, func)
                .and_then(|(def, args)| Instance::resolve(def, &args).ok())
                .is_some_and(|instance| {
                    crate::kani_middle::is_panic_function(
                        tcx,
                        instance,
                        &instance.name(),
                        crate::kani_middle::attributes::fn_marker(instance.def).as_ref(),
                    )
                }) =>
        {
            return false;
        }
        TerminatorKind::Call { func, args, destination, .. } => TerminatorKind::Call {
            func: func.clone(),
            args: args.clone(),
            destination: destination.clone(),
            target: Some(1),
            unwind: UnwindAction::Continue,
        },
        TerminatorKind::Drop { place, .. } => {
            TerminatorKind::Drop { place: place.clone(), target: 1, unwind: UnwindAction::Continue }
        }
        _ => return false,
    };
    let alone = Body::new(
        vec![
            BasicBlock {
                statements: vec![],
                terminator: Terminator { kind, source_info: source_info.clone() },
            },
            BasicBlock {
                statements: vec![],
                terminator: Terminator { kind: TerminatorKind::Return, source_info },
            },
        ],
        body.locals().to_vec(),
        body.arg_count(),
        vec![],
        None,
        span,
    );
    stub_clause_effects(tcx, &alone)
}

/// The blocks of the code that a footprint proof's closure runs to evaluate the footprint's
/// clauses, which the program never runs: from the target of each start mark up to its end mark,
/// whose statements count. One region lies between the proof's marks 0 and 1, before the body:
/// there the contract macros evaluate the conditions, the bounds of the ranges and of the keeps'
/// `where` clauses, the holders of field sources and the boxes of `frees` items, and take the
/// addresses of the statics and stored places. The other lies between mark 9 and the keeps' end
/// checks (mark 8), after the body: there they compute the addresses of the kept pointers in the
/// result, through the fields that the keeps name. Only the proof's own closure holds marks 0, 1
/// and 9. `None` where the marks are not those the macros write (a start without exactly one end,
/// or a start twice), which fails closed; no region where the body holds no start.
fn footprint_clause_regions(body: &MutableBody) -> Option<Vec<(Vec<bool>, usize)>> {
    use crate::kani_middle::clause_exits::successors;
    let blocks = body.blocks();
    let mut marks: HashMap<u128, Vec<(usize, Option<usize>)>> = HashMap::new();
    for (index, block) in blocks.iter().enumerate() {
        let TerminatorKind::Call { func, args, target, .. } = &block.terminator.kind else {
            continue;
        };
        if !direct_callee(body, func).is_some_and(|instance| {
            KaniFunction::try_from(instance) == Ok(KaniFunction::Model(KaniModel::FootprintMark))
        }) {
            continue;
        }
        if let Some(phase) = args.first().and_then(const_uint) {
            marks.entry(phase).or_default().push((index, *target));
        }
    }
    let mut regions = vec![];
    for (start, end) in [(0, 1), (9, 8)] {
        let starts = marks.get(&start).cloned().unwrap_or_default();
        if starts.is_empty() {
            continue;
        }
        let ends = marks.get(&end).cloned().unwrap_or_default();
        let ([(_, Some(first))], [(end_block, _)]) = (starts.as_slice(), ends.as_slice()) else {
            return None;
        };
        let mut in_region = vec![false; blocks.len()];
        let mut queue = vec![*first];
        while let Some(index) = queue.pop() {
            if index == *end_block || in_region[index] {
                continue;
            }
            in_region[index] = true;
            queue.extend(successors(&blocks[index].terminator.kind));
        }
        regions.push((in_region, *end_block));
    }
    Some(regions)
}

/// Whether the code that a footprint proof runs to evaluate the footprint's clauses
/// (`footprint_clause_regions`) may change or cut the executions in which the proof checks the
/// body, or its end (`MSG_FP_CLAUSE_EFFECT`). The program never runs that code, and the proof runs
/// it in specification mode, where the checks see nothing: a condition that sets `*p = 0` would
/// leave the body only the executions in which `*p` is 0, and an assumption in the `Deref` of a
/// kept field would leave the end check only some of the body's executions.
/// - Its statements are the macros' own: they write the code's own locals (the values of the
///   conditions and ranges, the holders, the addresses, the guards of the clauses' brackets and
///   their drop flags), without a dereference. A write through a dereference, or to an argument or
///   the return place of the closure, and a copy into memory are effects.
/// - The user's code runs in its calls: the closure of each condition and bound, and a `Deref`
///   that a source, a `frees` item or a kept field is reached through. A call or drop whose place
///   is not such a local, or whose walk on its own (`clause_call_effects`, the clause walk) finds
///   an effect, other than a panic, is one: a write outside the walk's frames, `kani::assume`, a
///   call of a foreign function, of one without a body or through a pointer, inline assembly, a
///   loop with a contract. Kani's footprint hooks have empty bodies.
///
/// A body whose marks are not the macros' fails closed (`footprint_clause_regions`).
fn footprint_clause_effects(tcx: TyCtxt, body: &MutableBody) -> bool {
    let Some(regions) = footprint_clause_regions(body) else { return true };
    let blocks = body.blocks();
    // A local of the code's own: no argument nor the return place, and no dereference.
    let own = |place: &Place| {
        place.local > body.arg_count()
            && !place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref))
    };
    for (in_region, end) in &regions {
        for (index, block) in blocks.iter().enumerate() {
            if !in_region[index] && index != *end {
                continue;
            }
            for stmt in &block.statements {
                match &stmt.kind {
                    StatementKind::Assign(place, _)
                    | StatementKind::SetDiscriminant { place, .. } => {
                        if !own(place) {
                            return true;
                        }
                    }
                    StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(_)) => {
                        return true;
                    }
                    StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(_))
                    | StatementKind::StorageLive(_)
                    | StatementKind::StorageDead(_)
                    | StatementKind::StorageAlloc(_)
                    | StatementKind::FakeRead(..)
                    | StatementKind::PlaceMention(_)
                    | StatementKind::AscribeUserType { .. }
                    | StatementKind::Coverage(_)
                    | StatementKind::ConstEvalCounter
                    | StatementKind::Nop => {}
                }
            }
            if !in_region[index] {
                continue;
            }
            match &block.terminator.kind {
                TerminatorKind::Call { destination: place, .. }
                | TerminatorKind::Drop { place, .. } => {
                    if !own(place) || clause_call_effects(tcx, body, &block.terminator) {
                        return true;
                    }
                }
                TerminatorKind::InlineAsm { .. } => return true,
                TerminatorKind::Goto { .. }
                | TerminatorKind::SwitchInt { .. }
                | TerminatorKind::Resume
                | TerminatorKind::Abort
                | TerminatorKind::Return
                | TerminatorKind::Unreachable
                | TerminatorKind::Assert { .. } => {}
            }
        }
    }
    false
}

/// Whether the code that a footprint proof runs to evaluate the footprint's clauses
/// (`footprint_clause_regions`) may fail a check of the class `panic` (`MSG_FP_CLAUSE_PANIC`),
/// which ends the execution without a failure in a harness that expects a panic (the driver
/// counts it as the expected one) and with `--prove-safety-only` (Kani compiles it to an
/// assumption): where the effects walk (`footprint_clause_effects`) takes a panic as a failure
/// that Kani reports, these ways make it a cut. Each terminator of the regions is walked with
/// `clause_may_panic`; a body whose marks are not the macros' fails closed.
fn footprint_clause_may_panic(tcx: TyCtxt, body: &MutableBody) -> bool {
    let Some(regions) = footprint_clause_regions(body) else { return true };
    let blocks = body.blocks();
    let mut visited = HashSet::new();
    regions.iter().any(|(in_region, _)| {
        blocks.iter().enumerate().any(|(index, block)| {
            in_region[index]
                && clause_may_panic(tcx, body.locals(), &block.terminator, &mut visited)
        })
    })
}

/// Whether the terminator `terminator` of clause code, in a body with `locals`, may fail a check
/// of the class `panic`, itself or in what it calls or drops, transitively: an `Assert` terminator
/// of the kinds that Kani reports as a panic (an overflow, an index out of bounds, a division by
/// zero; not the checks of pointers and enums, which are safety checks), a call of a panic function (`is_panic_function`, which `panic!`, `unwrap` and
/// `process::exit` reach), Kani's hooks of `panic` and `assert!` (`KaniHook::Panic`,
/// `KaniHook::PanicAssert`), the abort intrinsics, inline assembly, and every call it cannot
/// follow: through a pointer, of a foreign function, of one without a body or with an explicit
/// tail call. Past 4096 functions, the answer is yes. Kani's other hooks and its intrinsics give
/// their checks other classes. `visited` holds the functions walked so far.
fn clause_may_panic(
    tcx: TyCtxt,
    locals: &[rustc_public::mir::LocalDecl],
    terminator: &Terminator,
    visited: &mut HashSet<String>,
) -> bool {
    const LIMIT: usize = 4096;
    let mut work: Vec<(Vec<rustc_public::mir::LocalDecl>, Terminator)> =
        vec![(locals.to_vec(), terminator.clone())];
    while let Some((locals, terminator)) = work.pop() {
        let callee = match &terminator.kind {
            // The classes that Kani's codegen gives Rust's assertions (`codegen_terminator`).
            TerminatorKind::Assert { msg, .. } => match msg {
                AssertMessage::BoundsCheck { .. }
                | AssertMessage::Overflow(..)
                | AssertMessage::OverflowNeg(..)
                | AssertMessage::DivisionByZero(..)
                | AssertMessage::RemainderByZero(..)
                | AssertMessage::ResumedAfterReturn(..)
                | AssertMessage::ResumedAfterPanic(..)
                | AssertMessage::ResumedAfterDrop(..) => return true,
                AssertMessage::MisalignedPointerDereference { .. }
                | AssertMessage::NullPointerDereference
                | AssertMessage::NullReferenceConstructed
                | AssertMessage::InvalidEnumConstruction(..) => continue,
            },
            TerminatorKind::InlineAsm { .. } => return true,
            TerminatorKind::Call { func, .. } => {
                let Some(RigidTy::FnDef(def, args)) =
                    func.ty(&locals).ok().and_then(|ty| ty.kind().rigid().cloned())
                else {
                    return true;
                };
                // An intrinsic that Kani models: only the abort ones panic. One that it does not
                // model runs its fallback body, which is walked as a function's.
                if let Some(intrinsic) = def.as_intrinsic() {
                    match intrinsic_fallback(def, &args) {
                        None => return true,
                        Some(Some(fallback)) => {
                            if !visited.insert(fallback.mangled_name()) {
                                continue;
                            }
                            let Some(fallback_body) = fallback.body() else { return true };
                            let fallback_locals = fallback_body.locals().to_vec();
                            for block in fallback_body.blocks {
                                work.push((fallback_locals.clone(), block.terminator));
                            }
                            continue;
                        }
                        Some(None) => {
                            if matches!(intrinsic.fn_name().as_str(), "abort" | "abort_immediate") {
                                return true;
                            }
                            continue;
                        }
                    }
                }
                match KaniFunction::try_from(def) {
                    Ok(KaniFunction::Hook(KaniHook::Panic | KaniHook::PanicAssert)) => return true,
                    // Kani's own bookkeeping of contract clauses, whose arithmetic its guards keep
                    // in range.
                    Ok(
                        KaniFunction::Hook(_)
                        | KaniFunction::Intrinsic(_)
                        | KaniFunction::Model(
                            KaniModel::EnterContractClause
                            | KaniModel::ExitContractClause
                            | KaniModel::EnterContractClauseGuard
                            | KaniModel::InContractClause,
                        ),
                    ) => continue,
                    _ => {}
                }
                let Ok(callee) = Instance::resolve(def, &args) else { return true };
                if crate::kani_middle::is_panic_function(
                    tcx,
                    callee,
                    &callee.name(),
                    crate::kani_middle::attributes::fn_marker(callee.def).as_ref(),
                ) {
                    return true;
                }
                callee
            }
            TerminatorKind::Drop { place, .. } => {
                let Ok(ty) = place.ty(&locals) else { return true };
                Instance::resolve_drop_in_place(ty)
            }
            TerminatorKind::Goto { .. }
            | TerminatorKind::SwitchInt { .. }
            | TerminatorKind::Resume
            | TerminatorKind::Abort
            | TerminatorKind::Return
            | TerminatorKind::Unreachable => continue,
        };
        if callee.is_foreign_item()
            || !matches!(callee.kind, InstanceKind::Item | InstanceKind::Shim)
        {
            return true;
        }
        if !visited.insert(callee.mangled_name()) {
            continue;
        }
        if visited.len() > LIMIT || has_explicit_tail_call(tcx, callee) {
            return true;
        }
        let Some(callee_body) = callee.body() else { return true };
        let callee_locals = callee_body.locals().to_vec();
        for block in callee_body.blocks {
            work.push((callee_locals.clone(), block.terminator));
        }
    }
    false
}

/// Whether the code of the regions of loop clauses (the statements of the blocks of `stmts`, and
/// the terminators of those of `terms`) may write outside the regions' own locals, or calls or
/// drops something that may (see `loop_contract_effects`).
fn region_effects(tcx: TyCtxt, body: &MutableBody, stmts: &[bool], terms: &[bool]) -> bool {
    let blocks = body.blocks();
    // The locals that the function writes outside the regions: a write to one of them in a
    // region changes a value of the program. The arguments and the return place hold values from
    // outside. A local that only regions write is one of the macros' (a region's value, or a
    // binding that rustc's optimizations merged with it, such as the variable of a `prev` that
    // two regions write): a variable of the program is initialized outside, as the program, which
    // has no regions, must initialize it before a read. Its address may be taken outside: the
    // invariant's closure captures a binding by reference.
    // The loop contract transformation copies the initialization of a variable that a loop's
    // body declares to the head of the loop around it, a region's value among them: such a copy
    // is the region's own statement, the same span included, which no statement of the program
    // is.
    let region_writes: Vec<&Statement> = blocks
        .iter()
        .enumerate()
        .filter(|(index, _)| stmts[*index])
        .flat_map(|(_, block)| &block.statements)
        .collect();
    let mut outside: HashSet<Local> = (0..=body.arg_count()).collect();
    for (index, block) in blocks.iter().enumerate() {
        let statements_outside = !stmts[index];
        let terminator_outside = !terms[index];
        for stmt in &block.statements {
            let written = match &stmt.kind {
                StatementKind::Assign(place, _) => Some(place.local),
                StatementKind::SetDiscriminant { place, .. } => Some(place.local),
                // The storage markers write no value: a region's own value ends its storage
                // after the region.
                _ => None,
            };
            if statements_outside
                && let Some(local) = written
                && !region_writes.contains(&stmt)
            {
                outside.insert(local);
            }
        }
        if terminator_outside {
            match &block.terminator.kind {
                TerminatorKind::Call { destination, .. } => {
                    outside.insert(destination.local);
                }
                TerminatorKind::InlineAsm { operands, .. } => {
                    outside.extend(
                        operands.iter().filter_map(|op| op.out_place.as_ref()).map(|p| p.local),
                    );
                }
                _ => {}
            }
        }
    }
    let fresh = |place: &Place| {
        !outside.contains(&place.local)
            && !place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref))
    };
    let walk = |terminator: &Terminator| clause_call_effects(tcx, body, terminator);
    for (index, block) in blocks.iter().enumerate() {
        if !stmts[index] {
            continue;
        }
        for stmt in &block.statements {
            match &stmt.kind {
                StatementKind::Assign(place, _) | StatementKind::SetDiscriminant { place, .. } => {
                    if !fresh(place) {
                        return true;
                    }
                }
                // A copy into memory; Kani checks the condition of an `assume` intrinsic. A
                // storage marker writes no value: a local whose storage starts again has no value,
                // which only adds executions.
                StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(_)) => {
                    return true;
                }
                StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(_))
                | StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::StorageAlloc(_)
                | StatementKind::FakeRead(..)
                | StatementKind::PlaceMention(_)
                | StatementKind::AscribeUserType { .. }
                | StatementKind::Coverage(_)
                | StatementKind::ConstEvalCounter
                | StatementKind::Nop => {}
            }
        }
        if !terms[index] {
            continue;
        }
        match &block.terminator.kind {
            TerminatorKind::Call { destination, .. } => {
                if !fresh(destination) || walk(&block.terminator) {
                    return true;
                }
            }
            TerminatorKind::Drop { place, .. } => {
                if !fresh(place) || walk(&block.terminator) {
                    return true;
                }
            }
            TerminatorKind::InlineAsm { .. } => return true,
            TerminatorKind::Goto { .. }
            | TerminatorKind::SwitchInt { .. }
            | TerminatorKind::Resume
            | TerminatorKind::Abort
            | TerminatorKind::Return
            | TerminatorKind::Unreachable
            | TerminatorKind::Assert { .. } => {}
        }
    }
    false
}

/// Whether the clause walk (`stub_clause_effects`) can take a call of the Kani hook `hook` as free
/// of effects: it neither assumes nor writes the program's memory or the checks' state. A check
/// that assumes its condition after checking it (`SafetyCheck`) cuts only executions whose
/// failure Kani reports. Every hook is listed, so that a new one fails to compile until someone
/// decides.
fn clause_hook_pure(hook: KaniHook) -> bool {
    match hook {
        KaniHook::AnyRaw
        | KaniHook::Assert
        | KaniHook::Check
        | KaniHook::Cover
        | KaniHook::Exists
        | KaniHook::Forall
        | KaniHook::FloatToIntInRange
        | KaniHook::FootprintConditionalCheck
        | KaniHook::FootprintCover
        | KaniHook::FootprintGateCheck
        | KaniHook::InternalCover
        | KaniHook::IsAllocated
        | KaniHook::IsEnforcedContractInstance
        | KaniHook::GlobalObject
        | KaniHook::IdataPointsInto
        | KaniHook::InertObject
        | KaniHook::ReadOnlyObject
        | KaniHook::Panic
        | KaniHook::PanicAssert
        | KaniHook::AliasingShadowGet
        | KaniHook::AliasingDynCells
        | KaniHook::PointerObject
        | KaniHook::PointerOffset
        | KaniHook::SafetyCheck
        | KaniHook::SafetyCheckNoAssume
        | KaniHook::AliasingUbCheck
        | KaniHook::UnsupportedCheck
        | KaniHook::UntrackedDeref
        // The clause effect check's bookkeeping, in verifier-internal state, and its assertions;
        // `ClauseWrite` also assumes (on a fresh offset), and only its instrumentation calls it.
        | KaniHook::ClauseDealloc
        | KaniHook::ClauseEffectsCheck
        | KaniHook::ClauseEffectsEnter
        | KaniHook::ClauseEffectsExit
        | KaniHook::ClauseForbid
        | KaniHook::ClauseMarkOwned => true,
        KaniHook::Assume
        | KaniHook::ClauseWrite
        | KaniHook::ContractAssume
        | KaniHook::SliceValidityAssume
        | KaniHook::InitContracts
        | KaniHook::AliasingShadowDecl
        | KaniHook::AliasingShadowSet
        | KaniHook::HavocStatics => false,
    }
}

/// The same for Kani's intrinsics: the queries are free of effects; the value havocs have their
/// own rule in the walk, and the harness intrinsic is no clause's.
fn clause_intrinsic_pure(intrinsic: KaniIntrinsic) -> bool {
    match intrinsic {
        KaniIntrinsic::CheckedAlignOf
        | KaniIntrinsic::CheckedSizeOf
        | KaniIntrinsic::IsInitialized
        | KaniIntrinsic::ValidValue => true,
        KaniIntrinsic::AnyModifies | KaniIntrinsic::WriteAny | KaniIntrinsic::AutomaticHarness => {
            false
        }
    }
}

/// The pointers of a body that the clause walk (`stub_clause_effects`) knows to point only into
/// the frames of functions it visits: the arguments the caller passed such pointers in, and the
/// locals whose every assignment is a reference or raw pointer to a place of this frame, a
/// reborrow through such a pointer, or a copy or cast of one. A local whose address is taken is
/// not one of them (a write through that address may store any pointer in it). Everything else
/// may point anywhere: pointers loaded from memory, returned by calls, or to statics.
struct ClauseFrame {
    local: HashSet<Local>,
}

impl ClauseFrame {
    fn new(body: &Body, args_mask: u64) -> Self {
        let arg_count = body.arg_locals().len();
        let mut assigned: HashMap<Local, Vec<Rvalue>> = HashMap::new();
        let mut external: HashSet<Local> = HashSet::new();
        for block in &body.blocks {
            for stmt in &block.statements {
                if let StatementKind::Assign(place, rvalue) = &stmt.kind {
                    if place.projection.is_empty() {
                        assigned.entry(place.local).or_default().push(rvalue.clone());
                    }
                    if let Rvalue::Ref(_, _, taken) | Rvalue::AddressOf(_, taken) = rvalue
                        && !taken
                            .projection
                            .iter()
                            .any(|elem| matches!(elem, ProjectionElem::Deref))
                    {
                        external.insert(taken.local);
                    }
                }
            }
            if let TerminatorKind::Call { destination, .. } = &block.terminator.kind
                && destination.projection.is_empty()
            {
                external.insert(destination.local);
            }
        }
        let mut local: HashSet<Local> = (1..=arg_count)
            .filter(|arg| args_mask & (1u64 << (arg - 1).min(63)) != 0 && !external.contains(arg))
            .collect();
        // The largest set closed under the assignments: start from every assigned local, and
        // drop those with an assignment that does not keep the pointer in the frames.
        let mut candidates: HashSet<Local> =
            assigned.keys().copied().filter(|l| *l > arg_count && !external.contains(l)).collect();
        loop {
            let current: HashSet<Local> = local.union(&candidates).copied().collect();
            let next: HashSet<Local> = candidates
                .iter()
                .copied()
                .filter(|l| assigned[l].iter().all(|rvalue| rvalue_is_local(rvalue, &current)))
                .collect();
            if next.len() == candidates.len() {
                break;
            }
            candidates = next;
        }
        local.extend(candidates);
        ClauseFrame { local }
    }

    /// Whether a write to `place` writes a place of this frame, or through a pointer into the
    /// visited frames.
    fn write_is_local(&self, place: &Place) -> bool {
        place_is_local(place, &self.local)
    }

    fn operand_is_local(&self, operand: &Operand) -> bool {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => {
                place.projection.is_empty() && self.local.contains(&place.local)
            }
            _ => false,
        }
    }
}

/// Whether `place` is in the frames that `local` describes (`ClauseFrame`): a place of this frame,
/// or one that a single dereference of a pointer in `local` reaches.
fn place_is_local(place: &Place, local: &HashSet<Local>) -> bool {
    let mut derefs = place
        .projection
        .iter()
        .enumerate()
        .filter(|(_, elem)| matches!(elem, ProjectionElem::Deref))
        .map(|(index, _)| index);
    match (derefs.next(), derefs.next()) {
        (None, _) => true,
        (Some(0), None) => local.contains(&place.local),
        _ => false,
    }
}

/// Whether `rvalue` gives a pointer into the frames that `local` describes (`ClauseFrame`).
fn rvalue_is_local(rvalue: &Rvalue, local: &HashSet<Local>) -> bool {
    let place_is_local = |place: &Place| place_is_local(place, local);
    let operand_is_local = |operand: &Operand| match operand {
        Operand::Copy(place) | Operand::Move(place) => {
            place.projection.is_empty() && local.contains(&place.local)
        }
        _ => false,
    };
    match rvalue {
        Rvalue::Ref(_, _, place) | Rvalue::AddressOf(_, place) => place_is_local(place),
        Rvalue::Use(operand, ..) | Rvalue::Cast(_, operand, _) => operand_is_local(operand),
        _ => false,
    }
}

/// The Rust allocation function that a call of `instance` runs, if any: a foreign function that
/// codegen gives Kani's definition of the allocator, which it recognizes by the function's
/// trimmed name (`RUST_ALLOC_FNS`, `codegen_foreign_fn`), as the linker does by its symbol,
/// whatever crate declares it. The checks model exactly those calls as the allocator; a
/// function of any other name, even in a module named `alloc::alloc`, is a foreign call.
fn rust_alloc_fn(instance: Instance) -> Option<&'static str> {
    if !instance.is_foreign_item() {
        return None;
    }
    let name = instance.trimmed_name();
    crate::kani_middle::RUST_ALLOC_FNS.into_iter().find(|known| *known == name)
}

/// Whether `span` comes from an expansion of one of Kani's procedural macros (`kani_macros`):
/// the code the contract macros generate, as opposed to code a user wrote, which keeps its own
/// spans even inside a contract clause. The crate of the macros is recognized by where the
/// compiler loaded it from, not by its name, which a dependency can also have
/// (`attributes::from_kani_crate_expansion`).
fn from_kani_macros(tcx: TyCtxt, span: rustc_public::ty::Span) -> bool {
    crate::kani_middle::attributes::from_kani_crate_expansion(
        tcx,
        rustc_internal::internal(tcx, span),
        &["kani_macros"],
    )
}

/// How the covers of footprint contracts name an instantiation: its symbol name in
/// backquotes, which identifies it across the crate's units, then its path, for messages.
fn instance_cover_id(instance: Instance) -> String {
    format!("`{}` ({})", instance.mangled_name(), instance.name())
}

/// `instance_cover_id` of the instantiation of `owner` that the footprint stub `instance` (a
/// closure of `owner`'s contract) replaces; a name no proof has if it cannot be resolved, so that
/// the record of the ungated mode keeps the stub GATED.
fn fp_owner_instance_id(
    tcx: TyCtxt,
    owner: rustc_span::def_id::DefId,
    instance: Instance,
) -> String {
    match fp_owner_instance(tcx, owner, instance) {
        Some(resolved) => instance_cover_id(resolved),
        None => "`unresolved`".to_string(),
    }
}

/// The instantiation of the function `owner` whose contract's machinery `instance` is, if it
/// resolves: `instance` is one of `owner`'s closures, whose parent arguments are `owner`'s, or
/// `owner` itself. Any other function (a helper that the contract macros define in `owner`'s body,
/// with generic arguments of its own) has none.
fn fp_owner_instance(
    tcx: TyCtxt,
    owner: rustc_span::def_id::DefId,
    instance: Instance,
) -> Option<Instance> {
    if let TyKind::RigidTy(RigidTy::FnDef(def, _)) = instance.ty().kind()
        && rustc_internal::internal(tcx, def.def_id()) != owner
    {
        return None;
    }
    let args = owner_args(tcx, instance)?;
    rustc_middle::ty::Instance::try_resolve(
        tcx,
        TypingEnv::fully_monomorphized(),
        owner,
        tcx.mk_args(&args),
    )
    .ok()
    .flatten()
    .map(rustc_internal::stable)
}

/// Whether Kani's `Arbitrary` value of `ty` (or of its elements, for a slice) can be every value
/// of the type: Kani's own implementations for scalars, and arrays, slices, tuples, `Option` and
/// `Result` of such. User implementations, derived ones included, are not known to be. With
/// `any_bytes`, whether it can be every byte pattern a body can leave in a place of the type:
/// only for the types whose every byte pattern is a valid value, integers and floats, and arrays,
/// slices and tuples of them (not `bool`, `char`, nor the tags of `Option` and `Result`).
fn havoc_complete(tcx: TyCtxt, ty: Ty, any_bytes: bool, depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    match ty.kind().rigid() {
        Some(RigidTy::Int(_) | RigidTy::Uint(_) | RigidTy::Float(_)) => true,
        Some(RigidTy::Bool | RigidTy::Char) => !any_bytes,
        Some(RigidTy::Tuple(fields)) => {
            fields.iter().all(|field| havoc_complete(tcx, *field, any_bytes, depth + 1))
        }
        Some(RigidTy::Array(elem, _) | RigidTy::Slice(elem)) => {
            havoc_complete(tcx, *elem, any_bytes, depth + 1)
        }
        Some(RigidTy::Adt(def, args)) => {
            let internal = rustc_internal::internal(tcx, def.def_id());
            !any_bytes
                && (tcx.is_diagnostic_item(rustc_span::sym::Option, internal)
                    || tcx.is_diagnostic_item(rustc_span::sym::Result, internal))
                && args.0.iter().all(|arg| {
                    arg.ty().is_none_or(|ty| havoc_complete(tcx, *ty, any_bytes, depth + 1))
                })
        }
        _ => false,
    }
}

/// What a footprint stub's gate can check of a value of a type (`value_check`): nothing, where
/// every byte pattern is a value; the valid-value checks' predicate (`has_valid_value`, which
/// `ty_validity_per_offset` describes), where it tells exactly the values of the type; and
/// otherwise nothing it can rely on, so that the value is unknown and the stub stays gated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ValueCheck {
    /// Every byte pattern is a value: the predicate has no requirement.
    None,
    /// The predicate holds exactly for the values of the type (`validity_exact`).
    Exact,
    /// The predicate does not tell the values of the type, or is not generated for it.
    Unknown,
}

/// The check of values of type `ty` (sized) that a footprint stub's gate can rely on (`ValueCheck`).
/// With `lengths`, a slice reference counts as exact: the check of an argument's value comes with
/// the check of the length of each of its slice references, at their own paths (`FpArgLenValid`).
/// A value that holds a function pointer is unknown (`holds_fn_pointer`).
fn value_check(tcx: TyCtxt, ty: Ty, lengths: bool) -> ValueCheck {
    if !ty.layout().is_ok_and(|layout| layout.shape().is_sized())
        || !validity_exact(tcx, ty, 0, lengths)
        || holds_fn_pointer(tcx, ty, 0)
    {
        return ValueCheck::Unknown;
    }
    match crate::kani_middle::transform::check_values::ty_validity_per_offset(
        tcx,
        &MachineInfo::target(),
        ty,
        0,
    ) {
        Ok(reqs) if reqs.is_empty() => ValueCheck::None,
        Ok(_) => ValueCheck::Exact,
        Err(_) => ValueCheck::Unknown,
    }
}

/// Whether a value of `ty` holds a function pointer: in a field of a struct, an enum's variant or
/// a union, an element, or a closure's capture, not behind a pointer (the gate checks a pointee's
/// value at its own type). No harness can generate a function pointer (Kani has no
/// `kani::Arbitrary` for one), so a footprint's proof covers none of the function pointers that a
/// caller may pass: a body that reads one, to call it or only to test it, may then do what none of
/// the proof's runs did. The gate takes such a value as unknown (`value_check`), and the stub
/// stays gated. Past a depth of 16 it answers yes.
fn holds_fn_pointer<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty, depth: usize) -> bool {
    use rustc_middle::ty::TyKind as K;
    if depth > 16 {
        return true;
    }
    let internal = rustc_internal::internal(tcx, ty);
    let typing_env = TypingEnv::fully_monomorphized();
    let stable = |field_ty: Unnormalized<'tcx, rustc_middle::ty::Ty<'tcx>>| {
        rustc_internal::stable(tcx.normalize_erasing_regions(typing_env, field_ty))
    };
    match internal.kind() {
        K::FnPtr(..) => true,
        K::Array(elem, _) | K::Slice(elem) | K::Pat(elem, _) => {
            holds_fn_pointer(tcx, stable(Unnormalized::new(elem)), depth + 1)
        }
        K::Tuple(fields) => fields
            .iter()
            .any(|field| holds_fn_pointer(tcx, stable(Unnormalized::new(field)), depth + 1)),
        K::Closure(_, args) => args
            .as_closure()
            .upvar_tys()
            .iter()
            .any(|field| holds_fn_pointer(tcx, stable(Unnormalized::new(field)), depth + 1)),
        K::Adt(def, args) => def
            .all_fields()
            .any(|field| holds_fn_pointer(tcx, stable(field.ty(tcx, args)), depth + 1)),
        _ => false,
    }
}

/// Whether the valid-value predicate (`has_valid_value`, from `ty_validity_per_offset`) holds for
/// exactly the values of the sized type `ty`, up to the address bits of its pointers (a
/// reference's or a `Box`'s alignment, which the predicate does not check, is an address bit: the
/// placement theory's, outside these checks). The cases follow the predicate's: integers, floats
/// and thin raw pointers have no requirement; `bool` and `char` have the ranges it checks; thin
/// references and function pointers are non-null; a pattern type (`NonZero`, `NonNull`) over an
/// integer or a thin raw pointer has its range; arrays, tuples, structs and closures are exact
/// when their fields are, and unions have no requirement. An enum is exact where the predicate
/// checks its tag against exactly the valid tags (`enum_validity_exact`). Everything else is not:
/// wide pointers (the predicate checks neither a slice's length bound nor a vtable), `!`, function
/// items, `dyn`, foreign types and coroutines. No uninhabited type is exact (the predicate holds
/// for one although it has no value): `!` is not, nor is a type with an uninhabited field or
/// element that this walk reaches, nor an enum without variants. Nor is a reference or a `Box` to
/// an uninhabited type, and so no type that can hold one: the predicate checks only that it is
/// non-null, but no such reference is a value (a raw pointer to one is).
fn validity_exact<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty, depth: usize, lengths: bool) -> bool {
    use rustc_middle::ty::TyKind as K;
    if depth > 16 {
        return false;
    }
    let internal = rustc_internal::internal(tcx, ty);
    let typing_env = TypingEnv::fully_monomorphized();
    let stable = |field_ty: Unnormalized<'tcx, rustc_middle::ty::Ty<'tcx>>| {
        rustc_internal::stable(tcx.normalize_erasing_regions(typing_env, field_ty))
    };
    let thin = |pointee: rustc_middle::ty::Ty<'tcx>| {
        rustc_internal::stable(pointee).layout().is_ok_and(|layout| layout.shape().is_sized())
            || (lengths && matches!(pointee.kind(), K::Slice(_) | K::Str))
    };
    let inhabited = |pointee: rustc_middle::ty::Ty<'tcx>| {
        tcx.layout_of(typing_env.as_query_input(pointee))
            .is_ok_and(|layout| !layout.is_uninhabited())
    };
    match internal.kind() {
        K::Bool | K::Char | K::Int(_) | K::Uint(_) | K::Float(_) => true,
        K::RawPtr(pointee, _) => thin(pointee),
        K::Ref(_, pointee, _) => thin(pointee) && inhabited(pointee),
        K::FnPtr(..) => true,
        K::Pat(base, _) => match base.kind() {
            K::Int(_) | K::Uint(_) => true,
            K::RawPtr(pointee, _) => thin(pointee),
            _ => false,
        },
        K::Array(elem, _) => {
            validity_exact(tcx, stable(Unnormalized::new(elem)), depth + 1, lengths)
        }
        K::Tuple(fields) => fields
            .iter()
            .all(|field| validity_exact(tcx, stable(Unnormalized::new(field)), depth + 1, lengths)),
        K::Closure(_, args) => {
            args.as_closure().upvar_tys().iter().all(|field| {
                validity_exact(tcx, stable(Unnormalized::new(field)), depth + 1, lengths)
            })
        }
        K::Adt(def, _) if def.is_union() => true,
        K::Adt(def, args) if def.is_struct() => {
            (!def.is_box() || inhabited(args.type_at(0)))
                && def.all_fields().all(|field| {
                    validity_exact(tcx, stable(field.ty(tcx, args)), depth + 1, lengths)
                })
        }
        K::Adt(def, args) if def.is_enum() => {
            enum_validity_exact(tcx, ty, def, args, depth, lengths)
        }
        K::Adt(..)
        | K::Never
        | K::FnDef(..)
        | K::Str
        | K::Slice(_)
        | K::Dynamic(..)
        | K::Foreign(_)
        | K::CoroutineClosure(..)
        | K::Coroutine(..)
        | K::CoroutineWitness(..)
        | K::UnsafeBinder(_)
        | K::View(..)
        | K::Alias(..)
        | K::Param(_)
        | K::Bound(..)
        | K::Placeholder(_)
        | K::Infer(_)
        | K::Error(_) => false,
    }
}

/// `validity_exact` for an enum, by its layout: whether the valid-value predicate
/// (`ty_validity_per_offset`) holds for exactly the enum's values. The predicate checks the tag of
/// a directly tagged enum, and the scalar of a niche-encoded one, against the valid range of the
/// layout's first scalar, which can also hold values that encode no variant. It tells exactly:
/// - one variant (`Single`) without a stored tag (no `repr` of an integer or of C, whose tag the
///   predicate does not check): the variant's fields, as a struct's;
/// - a directly tagged enum (`Direct`) whose tag is the layout's first scalar, at offset 0 (a
///   `Scalar` or a `ScalarPair` layout, `tag_range`), whose variants' discriminants lie in the
///   tag's valid range and fill it without a gap, and whose variants' fields are all exact and
///   have no requirements of their own (or the predicate is not generated);
/// - a niche-encoded enum (`Niche`) whose layout is a single scalar, the tag, whose variants other
///   than the untagged one have no fields, whose untagged variant's fields are exact, and whose
///   niche variants do not include the untagged variant: the niche values then encode exactly
///   those variants. The niche values (one per niche variant, from `niche_start` up) and the
///   untagged variant's valid range must be disjoint and fill the scalar's valid range (the
///   predicate also needs the untagged variant's range to be a single range, or it is not
///   generated).
///
/// The layout facts these cases rest on (where the tag is, which values its valid range holds,
/// where the niche values are) are checked here, not assumed, so a compiler whose layouts differ
/// makes the enums unknown rather than wrong.
///
/// Every other enum is not exact, so that the checks that rely on the predicate keep the stubs
/// gated. Of those, a predicate that checks a tag against the discriminants of the inhabited
/// variants, and a niche scalar against the values that encode a valid variant, tells exactly:
/// - directly tagged enums with a gap between their discriminants, with an uninhabited variant,
///   or whose tag is not the layout's first scalar (an `Aggregate` layout);
/// - niche-encoded enums with a single-scalar layout whose untagged variant is among the niche
///   variants (its value in the niche range encodes nothing), whose other variants have fields
///   (zero-sized or uninhabited ones), or whose untagged variant's validity is not one range
///   (`char`).
///
/// Not even such a predicate tells: niche-encoded enums whose layout is not a single scalar,
/// directly tagged enums whose fields have requirements of their own, and uninhabited enums
/// (`Empty`), for which the predicate holds although no value is valid.
fn enum_validity_exact<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty,
    def: rustc_middle::ty::AdtDef<'tcx>,
    args: rustc_middle::ty::GenericArgs<'tcx>,
    depth: usize,
    lengths: bool,
) -> bool {
    let typing_env = TypingEnv::fully_monomorphized();
    let field_exact = |field: &rustc_middle::ty::FieldDef| {
        let field_ty =
            rustc_internal::stable(tcx.normalize_erasing_regions(typing_env, field.ty(tcx, args)));
        validity_exact(tcx, field_ty, depth + 1, lengths)
    };
    let Ok(layout) = ty.layout() else { return false };
    let shape = layout.shape();
    match &shape.variants {
        VariantsShape::Empty => false,
        VariantsShape::Single { index } => {
            def.repr().int.is_none()
                && !def.repr().c()
                && def.variants().iter_enumerated().all(|(variant_index, variant)| {
                    variant_index.as_usize() != index.to_index()
                        || variant.fields.iter().all(field_exact)
                })
        }
        VariantsShape::Multiple {
            tag,
            tag_encoding: TagEncoding::Niche { untagged_variant, niche_variants, niche_start },
            tag_field,
            ..
        } => {
            let untagged = untagged_variant.to_index();
            let niche = niche_variants.start().to_index()..=niche_variants.end().to_index();
            let Some((bits, range)) = tag_range(&shape, tag, *tag_field) else { return false };
            let mask = if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 };
            // The untagged variant's valid values: the valid range of its one field that is not
            // zero-sized, a scalar at the enum's offset 0.
            let payload = def.variants().iter_enumerated().find_map(|(variant_index, variant)| {
                (variant_index.as_usize() == untagged).then_some(variant)
            });
            let payload_range = payload.and_then(|variant| {
                let sized: Vec<_> = variant
                    .fields
                    .iter()
                    .filter_map(|field| {
                        let field_ty = rustc_internal::stable(
                            tcx.normalize_erasing_regions(typing_env, field.ty(tcx, args)),
                        );
                        field_ty.layout().ok().map(|layout| layout.shape())
                    })
                    .filter(|shape| shape.size.bytes() != 0)
                    .collect();
                match sized.as_slice() {
                    [field] => match field.value_repr {
                        ValueRepr::Scalar(Scalar::Initialized { valid_range, .. }) => {
                            Some(valid_range)
                        }
                        _ => None,
                    },
                    _ => None,
                }
            });
            let Some(payload_range) = payload_range else { return false };
            // The niche values, one per variant of `niche_variants` from `niche_start` up, and the
            // untagged variant's values are disjoint and fill the scalar's valid range, which the
            // predicate checks.
            let count = (*niche.end() as u128).wrapping_sub(*niche.start() as u128) + 1;
            let offset = |value: u128| value.wrapping_sub(range.start) & mask;
            let span = offset(range.end);
            let (p_lo, p_hi) = (offset(payload_range.start), offset(payload_range.end));
            let (n_lo, n_hi) = (offset(*niche_start), offset(niche_start.wrapping_add(count - 1)));
            let fills = p_lo <= p_hi
                && n_lo <= n_hi
                && p_hi <= span
                && n_hi <= span
                && (p_hi < n_lo || n_hi < p_lo)
                && (p_hi - p_lo + 1).checked_add(n_hi - n_lo + 1) == span.checked_add(1)
                && n_hi - n_lo + 1 == count;
            matches!(shape.value_repr, ValueRepr::Scalar(_))
                && fills
                && !niche.contains(&untagged)
                && def.variants().iter_enumerated().all(|(variant_index, variant)| {
                    if variant_index.as_usize() == untagged {
                        variant.fields.iter().all(field_exact)
                    } else {
                        variant.fields.is_empty()
                    }
                })
        }
        VariantsShape::Multiple { tag, tag_encoding: TagEncoding::Direct, tag_field, .. } => {
            let Some((bits, range)) = tag_range(&shape, tag, *tag_field) else { return false };
            let mask = if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 };
            let values: HashSet<u128> =
                def.discriminants(tcx).map(|(_, discr)| discr.val & mask).collect();
            let span = range.end.wrapping_sub(range.start) & mask;
            span < u128::MAX
                && values.iter().all(|value| value.wrapping_sub(range.start) & mask <= span)
                && values.len() as u128 == span + 1
                && def.variants().iter().all(|variant| variant.fields.iter().all(field_exact))
        }
    }
}

/// The size in bits and the valid range of an enum's tag, where the valid-value predicate checks
/// it: the tag is the layout's first scalar (`Scalar`, or `a` of a `ScalarPair`), at offset 0, and
/// initialized. `None` otherwise, where the predicate checks another scalar or none.
fn tag_range(shape: &LayoutShape, tag: &Scalar, tag_field: usize) -> Option<(u64, WrappingRange)> {
    let first = match &shape.value_repr {
        ValueRepr::Scalar(first) | ValueRepr::ScalarPair { a: first, .. } => Some(first),
        _ => None,
    };
    let at_zero = matches!(&shape.fields, FieldsShape::Arbitrary { offsets }
        if offsets.get(tag_field).is_some_and(|offset| offset.bytes() == 0));
    match first {
        Some(Scalar::Initialized { value, valid_range }) if at_zero && first == Some(tag) => {
            // A `bool` tag is 8 bits wide: `Primitive::size` gives it one bit.
            let bits = primitive_size(*value, &MachineInfo::target()).bits() as u64;
            (bits != 0 && bits <= 128).then_some((bits, *valid_range))
        }
        _ => None,
    }
}

/// Whether the Rust intrinsic `name` is a read-modify-write of an atomic: every atomic other than
/// a load, a store, an exchange, a compare-exchange and a fence (`atomic_or`, `atomic_xor`,
/// `atomic_and`, `atomic_nand`, `atomic_xadd`, `atomic_xsub`, `atomic_max`, `atomic_min`,
/// `atomic_umax`, `atomic_umin`).
fn is_atomic_rmw(name: &str) -> bool {
    name.starts_with("atomic_")
        && !["atomic_load", "atomic_store", "atomic_xchg", "atomic_cxchg"]
            .iter()
            .any(|kind| name.starts_with(kind))
        && !name.contains("fence")
}

/// Whether the escape bit reads a value of type `ty` as an integer word (`int_word_paths`): an
/// integer of a pointer's size or more, whose bits can name an object.
fn is_int_word(ty: Ty) -> bool {
    matches!(ty.kind().rigid(), Some(RigidTy::Int(_) | RigidTy::Uint(_)))
        && ty.layout().is_ok_and(|layout| {
            layout.shape().size.bytes() >= MachineInfo::target().pointer_width.bytes()
        })
}

/// Whether the ungated mode's walks (`prov_paths`) read a value of type `ty` as one pointer
/// word that may carry provenance: a pointer, or a function pointer.
fn is_prov_leaf(ty: Ty) -> bool {
    is_pointer(ty) || is_fn_ptr(ty)
}

/// Whether values of `ty` carry a tag: references and raw pointers.
fn is_pointer(ty: Ty) -> bool {
    let kind = ty.kind();
    kind.is_ref() || kind.is_raw_ptr()
}

/// The instance a call calls, if it is a direct call to a function with a body.
/// Whether `body` holds a footprint stub's start, the call `footprint_mark(3)`.
fn holds_stub_start(body: &MutableBody) -> bool {
    body.blocks().iter().any(|block| match &block.terminator.kind {
        TerminatorKind::Call { func, args, .. } => {
            direct_callee(body, func).is_some_and(|instance| {
                KaniFunction::try_from(instance)
                    == Ok(KaniFunction::Model(KaniModel::FootprintMark))
            }) && args.first().and_then(const_uint) == Some(3)
        }
        _ => false,
    })
}

/// Where a call of the Rust intrinsic `def` at `args` runs Rust code: the intrinsic's instance where
/// Kani runs its fallback body (`uses_kani_model` is false), which may call what it is passed
/// (`contract_check_requires` calls its closure), so that the walks of clause code and of a loop's
/// callees read that body as a function's; `Some(None)` where Kani models the intrinsic, whose
/// code the backend generates; `None` where it cannot resolve the call, which fails closed.
fn intrinsic_fallback(def: FnDef, args: &GenericArgs) -> Option<Option<Instance>> {
    let instance = Instance::resolve(def, args).ok()?;
    Some((!crate::intrinsics::uses_kani_model(&instance)).then_some(instance))
}

/// Whether `body` holds the start of a footprint proof (`footprint_mark(0)`), which only the proof's
/// own closure holds: the unreachable body that Kani gives a contract closure the unit does not use
/// (`FunctionWithContractPass`) does not.
fn holds_proof_begin(body: &MutableBody) -> bool {
    body.blocks().iter().any(|block| match &block.terminator.kind {
        TerminatorKind::Call { func, args, .. } => {
            direct_callee(body, func).is_some_and(|instance| {
                KaniFunction::try_from(instance)
                    == Ok(KaniFunction::Model(KaniModel::FootprintMark))
            }) && args.first().and_then(const_uint) == Some(0)
        }
        _ => false,
    })
}

fn direct_callee(body: &MutableBody, func: &Operand) -> Option<Instance> {
    let (def, args) = fn_def(body, func)?;
    // The checks model the accesses of intrinsics at the call (see `fallback_callee` for those
    // whose fallback body runs as well).
    if def.as_intrinsic().is_some() {
        return None;
    }
    let instance = Instance::resolve(def, &args).ok()?;
    matches!(instance.kind, InstanceKind::Item | InstanceKind::Shim).then_some(instance)
}

/// The intrinsic a call calls, if Kani compiles its fallback body rather than a model of its own
/// (`intrinsics::uses_kani_model`, as `typed_swap_nonoverlapping` behind `mem::swap`): the body
/// runs as a function, which reads its arguments' tags from the call buffer, so the call passes
/// them, besides the accesses and tags the checks model at the call.
fn fallback_callee(body: &MutableBody, func: &Operand) -> Option<Instance> {
    let (def, args) = fn_def(body, func)?;
    def.as_intrinsic()?;
    let instance = Instance::resolve(def, &args).ok()?;
    (!crate::intrinsics::uses_kani_model(&instance)).then_some(instance)
}

/// Whether `func` is an intrinsic (or Kani's model of one) that returns a pointer with the
/// provenance of its first argument: the pointer arithmetic behind `ptr::add` and friends, and
/// `aggregate_raw_ptr` behind `ptr::slice_from_raw_parts`.
fn provenance_intrinsic(body: &MutableBody, func: &Operand) -> bool {
    let Some((def, args)) = fn_def(body, func) else { return false };
    // Kani replaces `offset` by its own model before this pass runs. The window of the generated
    // pointer harness (`footprint_gen_buffer`) is its buffer, offset.
    if let Ok(instance) = Instance::resolve(def, &args)
        && matches!(
            KaniFunction::try_from(instance),
            Ok(KaniFunction::Model(KaniModel::Offset | KaniModel::FootprintGenBuffer))
        )
    {
        return true;
    }
    let Some(intrinsic) = def.as_intrinsic() else { return false };
    // `black_box` is a copy with a retag instead (`terminator_actions`).
    matches!(
        intrinsic.fn_name().as_str(),
        "aggregate_raw_ptr" | "arith_offset" | "offset" | "ptr_mask"
    )
}

/// Whether Miri protects places passed in place to the callee of a call (see
/// `Instrumenter::in_place_protections`): only a call that pushes a frame does, so not one of an
/// intrinsic or a foreign function, which Miri runs without one; Kani's own functions are not
/// the program's. Also returns whether the call goes through `dyn`, where Miri passes the
/// receiver's address in place of the receiver (`init_fn_call` in rustc_const_eval's
/// `interpret/call.rs`), so it does not protect the receiver.
fn protects_in_place(body: &MutableBody, func: &Operand) -> Option<bool> {
    if intrinsic_name(body, func).is_some() {
        return None;
    }
    let instance = fn_def(body, func).and_then(|(def, args)| Instance::resolve(def, &args).ok());
    match instance {
        Some(instance)
            if instance.is_foreign_item() || KaniFunction::try_from(instance).is_ok() =>
        {
            None
        }
        Some(instance) => Some(matches!(instance.kind, InstanceKind::Virtual { .. })),
        None => Some(false),
    }
}

/// The `move` arguments of a call that Miri may pass in place, with the receiver of a call
/// through `dyn` left out, and the call's destination.
fn in_place_candidates<'b>(
    body: &MutableBody,
    func: &Operand,
    args: &'b [Operand],
    destination: &'b Place,
) -> Option<(Vec<&'b Place>, &'b Place)> {
    let is_virtual = protects_in_place(body, func)?;
    let moves = args
        .iter()
        .enumerate()
        .filter(|(index, _)| !(is_virtual && *index == 0))
        .filter_map(|(_, arg)| match arg {
            Operand::Move(place) => Some(place),
            _ => None,
        })
        .collect();
    Some((moves, destination))
}

/// The locals of a call's places passed in place (its `move` arguments `moves` and its
/// `destination`) that two of them, neither behind a pointer, may share bytes of. Miri moves
/// every `move` argument of a call into memory when two of them, or one and the destination,
/// have the same local, or one starts by dereferencing a pointer (`move_definitely_disjoint` in
/// rustc_const_eval's `eval_callee_and_args`), and then protects them one after the other, and
/// the destination too since it is in memory then: the protections of places that overlap see
/// each other's accesses (`places_may_overlap`).
fn in_place_overlapping(
    body: &MutableBody,
    moves: &[&Place],
    destination: &Place,
) -> HashSet<Local> {
    let mut overlapping = HashSet::new();
    let places: Vec<&Place> = moves.iter().copied().chain(std::iter::once(destination)).collect();
    for (index, place) in places.iter().enumerate() {
        for other in &places[index + 1..] {
            if !has_deref(place) && !has_deref(other) && places_may_overlap(body, place, other) {
                overlapping.insert(place.local);
            }
        }
    }
    overlapping
}

/// The locals that two places passed in place to one call may share (`in_place_overlapping`).
/// They are treated as locals whose address is taken, so that the protections of their places,
/// which no other pointer can reach, are checked against each other.
fn in_place_aliased_locals(body: &MutableBody) -> HashSet<Local> {
    let mut aliased = HashSet::new();
    for block in body.blocks() {
        let TerminatorKind::Call { func, args, destination, .. } = &block.terminator.kind else {
            continue;
        };
        if let Some((moves, destination)) = in_place_candidates(body, func, args, destination) {
            aliased.extend(in_place_overlapping(body, &moves, destination));
        }
    }
    aliased
}

/// Whether `place` goes through a pointer.
fn has_deref(place: &Place) -> bool {
    place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref))
}

/// Whether dropping a value of `ty` in place may run code outside the standard library (`core`,
/// `alloc`, `std`) that gets a pointer into the value: a `Drop` impl of another crate on the
/// type or on a part of it, or a drop whose code Kani does not know here (a trait object's, a
/// coroutine's). Such code may keep a pointer derived from the `&mut` its `drop` gets; the
/// standard library's does not. A standard library `Drop` impl may drop values of its type
/// arguments in place (an array iterator's elements), so those count as parts. `seen` holds the
/// types already visited, for recursive types.
fn drop_may_run_user_code<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: rustc_middle::ty::Ty<'tcx>,
    seen: &mut HashSet<rustc_middle::ty::Ty<'tcx>>,
) -> bool {
    use rustc_middle::ty::TyKind;
    let typing_env = TypingEnv::fully_monomorphized();
    if !ty.needs_drop(tcx, typing_env) || !seen.insert(ty) {
        return false;
    }
    let mut part = |part_ty: Unnormalized<'tcx, rustc_middle::ty::Ty<'tcx>>| {
        drop_may_run_user_code(tcx, tcx.normalize_erasing_regions(typing_env, part_ty), seen)
    };
    match ty.kind() {
        TyKind::Adt(def, args) => {
            if let Some(destructor) = def.destructor(tcx) {
                let krate = tcx.crate_name(destructor.did.krate);
                if !matches!(krate.as_str(), "core" | "alloc" | "std") {
                    return true;
                }
                if args.types().any(|arg| part(Unnormalized::new(arg))) {
                    return true;
                }
            }
            def.all_fields().any(|field| part(field.ty(tcx, args)))
        }
        TyKind::Tuple(tys) => tys.iter().any(|part_ty| part(Unnormalized::new(part_ty))),
        TyKind::Array(elem, _) | TyKind::Slice(elem) | TyKind::Pat(elem, _) => {
            part(Unnormalized::new(elem))
        }
        TyKind::Closure(_, args) => {
            args.as_closure().upvar_tys().iter().any(|part_ty| part(Unnormalized::new(part_ty)))
        }
        _ => true,
    }
}

/// Whether two places that do not go through a pointer may share bytes: they have the same
/// local, and one contains the other or they first differ where their parts may overlap (two
/// indices, two variants of an enum, two fields of a union, a subslice). Two fields of a struct,
/// a tuple or one variant, or two constant indices counted from the same end, are disjoint.
fn places_may_overlap(body: &MutableBody, a: &Place, b: &Place) -> bool {
    if a.local != b.local {
        return false;
    }
    for (index, (x, y)) in a.projection.iter().zip(&b.projection).enumerate() {
        match (x, y) {
            _ if x == y => {}
            (ProjectionElem::Field(i, _), ProjectionElem::Field(j, _)) if i != j => {
                let prefix = Place { local: a.local, projection: a.projection[..index].to_vec() };
                return prefix.ty(body.locals()).map_or(true, |ty| {
                    matches!(ty.kind(), TyKind::RigidTy(RigidTy::Adt(def, _))
                        if def.kind() == AdtKind::Union)
                });
            }
            (
                ProjectionElem::ConstantIndex { offset: i, from_end: end_i, .. },
                ProjectionElem::ConstantIndex { offset: j, from_end: end_j, .. },
            ) if end_i == end_j && i != j => return false,
            _ => return true,
        }
    }
    true
}

/// For each block of `blocks` that ends with a call, the locals a pointer may reach where the
/// call runs: those whose address was taken (a reference or a raw pointer to a place of the
/// local) or that were dropped in place (whose drop glue gets a pointer to them) on some path to
/// the call, since the local's storage last began. These are the locals a place passed in place
/// may share bytes with another access during the call. A forward analysis whose facts only grow
/// and join by union: `StorageLive` and `StorageDead` end the facts of their local, whose next
/// storage is a new allocation.
fn reached_locals_at_calls(
    blocks: &[rustc_public::mir::BasicBlock],
) -> HashMap<usize, HashSet<Local>> {
    let mut at_calls = HashMap::new();
    if blocks.is_empty() {
        return at_calls;
    }
    let mut entry: Vec<Option<HashSet<Local>>> = vec![None; blocks.len()];
    entry[0] = Some(HashSet::new());
    let mut work = vec![0];
    while let Some(bb) = work.pop() {
        let mut reached = entry[bb].clone().unwrap_or_default();
        for stmt in &blocks[bb].statements {
            match &stmt.kind {
                StatementKind::Assign(
                    _,
                    Rvalue::Ref(_, _, place) | Rvalue::AddressOf(_, place),
                ) if !has_deref(place) => {
                    reached.insert(place.local);
                }
                StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                    reached.remove(local);
                }
                _ => {}
            }
        }
        match &blocks[bb].terminator.kind {
            TerminatorKind::Call { .. } => {
                at_calls.insert(bb, reached.clone());
            }
            TerminatorKind::Drop { place, .. } if !has_deref(place) => {
                reached.insert(place.local);
            }
            _ => {}
        }
        for succ in blocks[bb].terminator.successors() {
            match &mut entry[succ] {
                Some(known) => {
                    let len = known.len();
                    known.extend(reached.iter().copied());
                    if known.len() != len {
                        work.push(succ);
                    }
                }
                unknown @ None => {
                    *unknown = Some(reached.clone());
                    work.push(succ);
                }
            }
        }
    }
    at_calls
}

/// The name of the intrinsic a call calls, if it calls one.
fn intrinsic_name(body: &MutableBody, func: &Operand) -> Option<String> {
    let (def, _) = fn_def(body, func)?;
    Some(def.as_intrinsic()?.fn_name().to_string())
}

/// The function a call operand names, if it is a function item. Earlier passes call through
/// locals of function item type, so this looks at the operand's type.
fn fn_def(body: &MutableBody, func: &Operand) -> Option<(FnDef, GenericArgs)> {
    let RigidTy::FnDef(def, args) = func.ty(body.locals()).ok()?.kind().rigid()?.clone() else {
        return None;
    };
    Some((def, args))
}

/// The references nothing else holds the tag of: assigned once, by a reborrow, and otherwise only
/// used through a dereference (accesses to the pointee and reborrows of it, which get tags of
/// their own). A copy or move of the reference, or a raw pointer to its pointee, would carry the
/// same tag, so any of them excludes it; so does a reborrow that creates no tag, which
/// `Instrumenter::run` excludes since telling it apart needs the type queries. Once its storage
/// ends, nothing reaches its tag, unless a child outlives it, in which case the tag is not the
/// last one and the library keeps it.
fn dead_at_storage_dead(body: &Body) -> HashSet<Local> {
    struct Scan {
        whole: Vec<usize>,
        excluded: Vec<bool>,
    }
    impl MirVisitor for Scan {
        fn visit_statement(&mut self, stmt: &rustc_public::mir::Statement, location: Location) {
            // Storage markers are not uses.
            if !matches!(stmt.kind, StatementKind::StorageLive(_) | StatementKind::StorageDead(_)) {
                self.super_statement(stmt, location);
            }
        }
        fn visit_var_debug_info(&mut self, _: &rustc_public::mir::VarDebugInfo) {}
        fn visit_place(&mut self, place: &Place, ptx: PlaceContext, location: Location) {
            match place.projection.first() {
                None => self.whole[place.local] += 1,
                Some(ProjectionElem::Deref) => {}
                Some(_) => self.excluded[place.local] = true,
            }
            self.super_place(place, ptx, location);
        }
        fn visit_rvalue(&mut self, rvalue: &Rvalue, location: Location) {
            if let Rvalue::AddressOf(_, place) = rvalue {
                self.excluded[place.local] = true;
            }
            self.super_rvalue(rvalue, location);
        }
    }
    let n = body.locals().len();
    let mut scan = Scan { whole: vec![0; n], excluded: vec![false; n] };
    scan.visit_body(body);
    let mut defs: HashMap<Local, usize> = HashMap::new();
    for block in body.blocks.iter() {
        for stmt in &block.statements {
            if let StatementKind::Assign(place, Rvalue::Ref(..)) = &stmt.kind
                && place.projection.is_empty()
            {
                *defs.entry(place.local).or_insert(0) += 1;
            }
        }
    }
    defs.into_iter()
        .filter(|(local, n)| {
            *n == 1
                && scan.whole[*local] == 1
                && !scan.excluded[*local]
                && *local > body.arg_locals().len()
        })
        .map(|(local, _)| local)
        .collect()
}

/// The compiler temporaries whose only uses are one assignment of a reference and one move into a
/// call's arguments.
fn dead_after_call_temps(body: &Body) -> HashSet<Local> {
    struct Uses(Vec<usize>);
    impl MirVisitor for Uses {
        fn visit_statement(&mut self, stmt: &rustc_public::mir::Statement, location: Location) {
            // Storage markers are not uses.
            if !matches!(stmt.kind, StatementKind::StorageLive(_) | StatementKind::StorageDead(_)) {
                self.super_statement(stmt, location);
            }
        }
        fn visit_local(&mut self, local: &Local, _: PlaceContext, _: Location) {
            self.0[*local] += 1;
        }
    }
    let mut uses = Uses(vec![0; body.locals().len()]);
    uses.visit_body(body);
    let user: HashSet<Local> = body
        .var_debug_info
        .iter()
        .filter_map(|info| match &info.value {
            VarDebugInfoContents::Place(place) => Some(place.local),
            VarDebugInfoContents::Const(_) => None,
        })
        .collect();
    let mut refs = HashMap::new();
    let mut moves = HashMap::new();
    for block in body.blocks.iter() {
        for stmt in &block.statements {
            if let StatementKind::Assign(place, Rvalue::Ref(..)) = &stmt.kind
                && place.projection.is_empty()
            {
                *refs.entry(place.local).or_insert(0) += 1;
            }
        }
        if let TerminatorKind::Call { args, .. } = &block.terminator.kind {
            for arg in args {
                if let Operand::Move(place) = arg
                    && place.projection.is_empty()
                {
                    *moves.entry(place.local).or_insert(0) += 1;
                }
            }
        }
    }
    refs.into_iter()
        .filter(|(local, n)| {
            *n == 1
                && moves.get(local) == Some(&1)
                && uses.0[*local] == 2
                && *local > body.arg_locals().len()
                && !user.contains(local)
        })
        .map(|(local, _)| local)
        .collect()
}

/// The identifier of the trait method that `instance` implements (or is, for a default method), for
/// matching calls through `dyn` with their callees. Vtable shims of the method have it too, since
/// a vtable may point to them.
fn implemented_method_id(tcx: TyCtxt, instance: Instance) -> Option<u64> {
    let def_id = rustc_internal::internal(tcx, instance.def.def_id());
    let method =
        tcx.trait_item_of(def_id).or_else(|| tcx.trait_of_assoc(def_id).map(|_| def_id))?;
    Some(method_id(tcx, method))
}

/// The callee under whose identifier a drop of a place of type `ty` passes the new reference's tag
/// (`Action::DropRetag`): its drop glue `drop_glue`, or, for a trait object, whose drop calls the
/// glue its vtable names, the key of such drops (`dyn_drop_key`), which that glue answers.
fn drop_retag_callee(tcx: TyCtxt, ty: Ty, drop_glue: Instance) -> u64 {
    match ty.kind() {
        TyKind::RigidTy(RigidTy::Dynamic(..)) => {
            dyn_drop_key(tcx).unwrap_or_else(|| instance_id(drop_glue))
        }
        _ => instance_id(drop_glue),
    }
}

/// The identifier under which a drop of a trait object passes the tag of the reference to it to the
/// drop glue its vtable names (`Action::DropRetag` of a `dyn` place), like a call through `dyn` of
/// a trait method (`method_id`): that of the `drop_glue` lang item.
fn dyn_drop_key(tcx: TyCtxt) -> Option<u64> {
    tcx.lang_items().get(rustc_attr_ir::LangItem::DropGlue).map(|def| method_id(tcx, def))
}

/// `dyn_drop_key`, if `instance` is the drop glue of a sized type (the entry of the type's
/// vtables, `resolve_drop_in_place`), which a drop of a trait object calls through the vtable.
fn dyn_drop_glue_id(tcx: TyCtxt, instance: Instance) -> Option<u64> {
    let def = rustc_internal::internal(tcx, instance.def.def_id());
    if !tcx.is_lang_item(def, rustc_attr_ir::LangItem::DropGlue)
        && !tcx.is_diagnostic_item(rustc_span::sym::ptr_drop_in_place, def)
    {
        return None;
    }
    let ty = *instance.args().0.first()?.ty()?;
    let typing_env = TypingEnv::fully_monomorphized();
    if !rustc_internal::internal(tcx, ty).is_sized(tcx, typing_env)
        || Instance::resolve_drop_in_place(ty) != instance
    {
        return None;
    }
    dyn_drop_key(tcx)
}

/// How the callers of `instance` pass its arguments. rustc builds a closure body with one local
/// per argument and no `spread_arg` (Kani's codegen asserts the latter), while its callers pass a
/// tuple. Any other body with the rust-call ABI (a user `extern "rust-call"` function, or the
/// `ClosureOnceShim`, `FnPtrShim` and vtable shims of the `Fn*` methods) has the tuple as its last
/// local (`spread_arg`), as its callers pass it.
fn arg_layout(tcx: TyCtxt, instance: Instance) -> ArgLayout {
    if !matches!(instance.kind, InstanceKind::Item) {
        return ArgLayout::Locals;
    }
    match rustc_internal::internal(tcx, instance.ty()).kind() {
        rustc_middle::ty::TyKind::Closure(..) => ArgLayout::Tupled,
        rustc_middle::ty::TyKind::CoroutineClosure(..) => ArgLayout::EnvOnly,
        _ => ArgLayout::Locals,
    }
}

/// The identifier of the trait method a call through `dyn` calls, if `func` is one.
fn virtual_method_id(tcx: TyCtxt, body: &MutableBody, func: &Operand) -> Option<u64> {
    let (def, args) = fn_def(body, func)?;
    let instance = Instance::resolve(def, &args).ok()?;
    if !matches!(instance.kind, InstanceKind::Virtual { .. }) {
        return None;
    }
    Some(method_id(tcx, rustc_internal::internal(tcx, def.def_id())))
}

/// Whether `func` is `core::ptr::drop_in_place` or the drop glue it calls (`core::ptr::drop_glue`,
/// which the compiler replaces by the type's drop glue).
fn is_drop_in_place(tcx: TyCtxt, body: &MutableBody, func: &Operand) -> bool {
    fn_def(body, func).is_some_and(|(def, _)| {
        let def = rustc_internal::internal(tcx, def.def_id());
        tcx.is_lang_item(def, rustc_attr_ir::LangItem::DropGlue)
            || tcx.is_diagnostic_item(rustc_span::sym::ptr_drop_in_place, def)
    })
}

/// The type that a call of `core::ptr::drop_in_place` or of the drop glue drops, if `func` is one
/// of them.
fn drop_in_place_ty(tcx: TyCtxt, body: &MutableBody, func: &Operand) -> Option<Ty> {
    if !is_drop_in_place(tcx, body, func) {
        return None;
    }
    let (_, args) = fn_def(body, func)?;
    args.0.first().and_then(|arg| arg.ty()).copied()
}

/// Whether dropping a value of type `ty` may call the drop of a trait object through its vtable
/// (code the harness chose, in the proof of a footprint): `ty` mentions a trait object anywhere, in
/// its generic arguments, the fields of its types, behind pointers, in arrays, slices, tuples or
/// closure captures. Conservative: past a limit on the types visited, `true`.
fn may_drop_dyn(tcx: TyCtxt, ty: Ty) -> bool {
    use rustc_middle::ty::TyKind as InternalTyKind;
    const MAX_TYPES: usize = 256;
    let mut todo = vec![rustc_internal::internal(tcx, ty)];
    let mut seen = HashSet::new();
    while let Some(ty) = todo.pop() {
        if !seen.insert(ty) {
            continue;
        }
        if seen.len() > MAX_TYPES {
            return true;
        }
        for component in ty.walk().filter_map(|arg| arg.as_type()) {
            match component.kind() {
                InternalTyKind::Dynamic(..) => return true,
                InternalTyKind::Adt(def, args) => {
                    todo.extend(
                        def.all_fields().map(|field| field.ty(tcx, args).skip_normalization()),
                    );
                }
                _ => {}
            }
        }
    }
    false
}

/// A stable identifier of a trait method, for matching the dynamic calls of a method with the
/// entries of its implementations: from the definition's path hash, which identifies it (with its
/// crate's identity), not from its printed path, which a method of another crate can share.
fn method_id(tcx: TyCtxt, method: rustc_hir::def_id::DefId) -> u64 {
    let mut hasher = DefaultHasher::new();
    "dyn method".hash(&mut hasher);
    tcx.def_path_hash(method).hash(&mut hasher);
    hasher.finish().max(1)
}

/// The operands that name `callee` in the library's call buffer: its identifier or address, and
/// the key of the signature of a call through a function pointer (0 for other calls).
fn call_key_operands(body: &mut MutableBody, callee: &CallKey, span: Span) -> (Operand, Operand) {
    match callee {
        CallKey::Id(id) => (
            body.new_uint_operand(*id as u128, UintTy::U64, span),
            body.new_uint_operand(0, UintTy::U64, span),
        ),
        CallKey::Addr { local, sig } => (
            Operand::Copy(Place::from(*local)),
            body.new_uint_operand(*sig as u128, UintTy::U64, span),
        ),
    }
}

/// Whether `ty` is a function pointer.
fn is_fn_ptr(ty: Ty) -> bool {
    matches!(ty.kind(), TyKind::RigidTy(RigidTy::FnPtr(_)))
}

/// `instance`, if a function pointer can point to it: a function (not a shim) whose function
/// item reifies to `instance` itself. A function whose function pointers point to a shim is not
/// one (the shim is the target, and calls it directly). Neither is a shim, such as the one that
/// a closure coerced to a function pointer is called through, whose function item has another
/// signature than the function pointer. Nor is a function of the `rust-call` ABI (such as
/// `<Box<dyn FnOnce()> as FnOnce<()>>::call_once`), whose function pointer takes its arguments as
/// one tuple while its body takes them separately, or one with an unsized parameter
/// (`unsized_fn_params`), which cannot be reified.
fn fn_ptr_target(tcx: TyCtxt, body: &MutableBody, instance: Instance) -> Option<Instance> {
    if instance.kind != InstanceKind::Item {
        return None;
    }
    let fn_item = instance.ty();
    let TyKind::RigidTy(RigidTy::FnDef(def, args)) = fn_item.kind() else { return None };
    let typing_env = TypingEnv::fully_monomorphized();
    if fn_item.kind().fn_sig()?.value.abi == Abi::RustCall
        || body.locals()[1..=body.arg_count()]
            .iter()
            .any(|decl| !rustc_internal::internal(tcx, decl.ty).is_sized(tcx, typing_env))
    {
        return None;
    }
    (Instance::resolve_for_fn_ptr(def, &args).ok()? == instance).then_some(instance)
}

/// Hash into `hasher` the shape of a parameter or result type that `fn_sig_key` compares. The
/// pointers that the checks track a tag for and that Miri accepts for one another at a call
/// (`layout_compat` in rustc_const_eval's `call.rs`) have one shape: references, raw pointers
/// and `Box`es with the global allocator, to a pointee with the same metadata type, also inside
/// `repr(transparent)` structs (`NonNull`), which Miri unfolds. Any other type is its own shape:
/// a function pointer or a union (`MaybeUninit`) holds no pointer the checks track, even where it
/// has a pointer's ABI.
fn abi_shape<'tcx>(tcx: TyCtxt<'tcx>, ty: rustc_middle::ty::Ty<'tcx>, hasher: &mut DefaultHasher) {
    use rustc_middle::ty::TyKind as K;
    let typing_env = TypingEnv::fully_monomorphized();
    let normalize = |ty: Unnormalized<'tcx, rustc_middle::ty::Ty<'tcx>>| {
        tcx.normalize_erasing_regions(typing_env, ty)
    };
    let pointee = match ty.kind() {
        K::Ref(_, pointee, _) | K::RawPtr(pointee, _) => Some(pointee),
        _ if ty.is_box_global(tcx) => Some(ty.expect_boxed_ty()),
        _ => None,
    };
    if let Some(pointee) = pointee {
        0u8.hash(hasher);
        tcx.type_id_hash(pointee.ptr_metadata_ty(tcx, normalize)).as_u128().hash(hasher);
        return;
    }
    match ty.kind() {
        K::Adt(def, args) if def.is_struct() && def.repr().transparent() => {
            let inner: Vec<_> = def
                .non_enum_variant()
                .fields
                .iter()
                .map(|field| normalize(field.ty(tcx, args)))
                .filter(|field_ty| {
                    !tcx.layout_of(typing_env.as_query_input(*field_ty))
                        .is_ok_and(|layout| layout.is_1zst())
                })
                .collect();
            if let [inner] = inner.as_slice() {
                return abi_shape(tcx, *inner, hasher);
            }
        }
        K::Pat(base, _) => return abi_shape(tcx, base, hasher),
        _ => {}
    }
    1u8.hash(hasher);
    tcx.type_id_hash(ty).as_u128().hash(hasher);
}

/// A stable identifier of a function instance, for matching callers with callees.
fn instance_id(instance: Instance) -> u64 {
    let mut hasher = DefaultHasher::new();
    instance.mangled_name().hash(&mut hasher);
    // Zero means "no pending call" in the library.
    hasher.finish().max(1)
}

/// The value of a constant unsigned integer operand (the literals of the footprint hooks).
fn const_uint(operand: &Operand) -> Option<u128> {
    let Operand::Constant(constant) = operand else { return None };
    match constant.const_.kind() {
        ConstantKind::Allocated(alloc) => alloc.read_uint().ok(),
        _ => None,
    }
}

/// The blocks that no execution reaches: those that only the arm not taken of a switch on a
/// `bool` constant leads to, such as the branch `if false { .. }` in which the loop contract
/// macros type-check a clause as the body of a closure (`reject_moves`), which borrows the
/// variables it captures. The addresses taken there are never taken.
fn constant_dead_blocks(blocks: &[rustc_public::mir::BasicBlock]) -> HashSet<usize> {
    let mut seen = HashSet::new();
    let mut stack = vec![0];
    while let Some(bb) = stack.pop() {
        if bb >= blocks.len() || !seen.insert(bb) {
            continue;
        }
        let block = &blocks[bb];
        if let TerminatorKind::SwitchInt { discr, targets } = &block.terminator.kind {
            // The discriminant is a constant, or a local that the block's last statement sets
            // to one (`_8 = false; switchInt(move _8)`).
            let value = const_bool(discr).or_else(|| match (discr, block.statements.last()) {
                (
                    Operand::Copy(place) | Operand::Move(place),
                    Some(Statement {
                        kind: StatementKind::Assign(lhs, Rvalue::Use(constant, _)),
                        ..
                    }),
                ) if place.projection.is_empty() && lhs == place => const_bool(constant),
                _ => None,
            });
            if let Some(value) = value {
                let value = value as u128;
                let target = targets
                    .branches()
                    .find(|(branch, _)| *branch == value)
                    .map_or(targets.otherwise(), |(_, target)| target);
                stack.push(target);
                continue;
            }
        }
        stack.extend(block.terminator.successors());
    }
    (0..blocks.len()).filter(|bb| !seen.contains(bb)).collect()
}

/// The value of a constant `bool` operand.
fn const_bool(operand: &Operand) -> Option<bool> {
    let Operand::Constant(constant) = operand else { return None };
    match constant.const_.kind() {
        ConstantKind::Allocated(alloc) => alloc.read_bool().ok(),
        _ => None,
    }
}

fn bool_operand(value: bool, span: Span) -> Operand {
    Operand::Constant(ConstOperand { span, user_ty: None, const_: MirConst::from_bool(value) })
}

fn unit_place(body: &mut MutableBody, span: Span) -> Place {
    Place::from(body.new_local(Ty::new_tuple(&[]), span, Mutability::Not))
}

/// A pass over the whole codegen unit for the watched-tag monitor (cost option `noexp`). If no
/// reachable function creates a pointer from an integer (the model `WatchedNoteExposed`, which
/// the instrumentation calls at every such cast, is not reachable), no tag is ever
/// `EXPOSED_TAG`: no access is a wildcard access, no wildcard tree exists, and the exposure slots
/// only change what wildcard accesses read. The harness's initialization then gets no exposure
/// slots (`k = 0`) and `WATCHED_OPT_TMUT` (`T` only at protected retags of mutable references: a
/// shared reference's protector end is a read, which changes no other slot in a run without an
/// earlier violation).
#[derive(Debug, Clone)]
pub struct WatchedUnitPass {
    pub kani_functions: HashMap<KaniFunction, FnDef>,
}

impl crate::kani_middle::transform::GlobalPass for WatchedUnitPass {
    fn is_enabled(&self, query_db: &QueryDb) -> bool {
        // Not with footprint contracts, whose monitor runs without cost options (`cost_opt`).
        query_db.args().ub_check.contains(&ExtraChecks::Aliasing)
            && watched_monitor(query_db)
            && !footprints_enabled(query_db)
            && cost_opt("noexp")
    }

    fn transform(
        &mut self,
        tcx: TyCtxt,
        _call_graph: &crate::kani_middle::reachability::CallGraph,
        starting_items: &[rustc_public::mir::mono::MonoItem],
        instances: Vec<Instance>,
        transformer: &mut crate::kani_middle::transform::BodyTransformation,
    ) -> bool {
        let Some(note) = self.kani_functions.get(&KaniModel::WatchedNoteExposed.into()) else {
            return false;
        };
        if instances.iter().any(|instance| instance.def.def_id() == note.def_id()) {
            return false;
        }
        let init = self.kani_functions[&KaniModel::WatchedInitialize.into()];
        for item in starting_items {
            let rustc_public::mir::mono::MonoItem::Fn(instance) = item else { continue };
            let mut body = MutableBody::from(transformer.body(tcx, *instance));
            let mut changed = false;
            for bb in 0..body.blocks().len() {
                let mut terminator = body.blocks()[bb].terminator.clone();
                let TerminatorKind::Call { func, args, .. } = &mut terminator.kind else {
                    continue;
                };
                let Ok(func_ty) = func.ty(body.locals()) else { continue };
                let TyKind::RigidTy(RigidTy::FnDef(def, _)) = func_ty.kind() else { continue };
                if def != init || args.len() != 2 {
                    continue;
                }
                let span = terminator.source_info.span;
                // `16 * version + k`: keep the version, no exposure slots.
                let config = watched_config() & 0xF0;
                let opts = watched_opts() | 2;
                args[0] = body.new_uint_operand(config as u128, UintTy::U8, span);
                args[1] = body.new_uint_operand(opts as u128, UintTy::U32, span);
                body.replace_terminator(&SourceInstruction::Terminator { bb }, terminator);
                changed = true;
            }
            if changed {
                transformer.cache.insert(
                    *instance,
                    crate::kani_middle::transform::TransformationResult(body.into(), true),
                );
            }
        }
        false
    }
}
