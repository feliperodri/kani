// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

extern crate clap;

use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet, HashSet},
    path::PathBuf,
};
use strum_macros::{Display, EnumString};

pub use artifact::ArtifactType;
pub use cbmc_solver::CbmcSolver;
pub use harness::*;
pub use vtable::*;

pub mod artifact;
mod cbmc_solver;
mod harness;
pub mod unstable;
mod vtable;

pub use unstable::{EnabledUnstableFeatures, UnstableFeature};

/// The default maximum length for nondeterministic slices that automatic harnesses generate.
/// Verification results for functions taking `&[T]`/`&mut [T]` arguments are only valid up to
/// this bound. The default must stay below Kani's default unwinding bound (20), so that loops
/// iterating over such a slice can be fully unwound by default.
pub const AUTOHARNESS_SLICE_BOUND: u64 = 16;

/// The default maximum length (in bytes) for nondeterministic strings that automatic harnesses
/// generate. Strings use a much smaller bound than slices: the generated string is the longest
/// valid-UTF-8 prefix of nondeterministic bytes, and reasoning about UTF-8 validity is
/// expensive. On top of that, a harness that decodes every `char` (e.g. `s.chars().count()`)
/// unwinds the decoding loop up to the default bound (20) over symbolic bytes, so the cost grows
/// steeply with the number of bytes: on a typical machine 8 bytes already exceed Kani's default
/// 60s harness timeout for such harnesses, while 4 stay comfortably within it (though a
/// char-decoding harness can still approach the timeout on slow machines, so callers that must
/// not time out should raise `--harness-timeout`).
pub const AUTOHARNESS_STR_BOUND: u64 = 4;

/// The default bound for nondeterministic values of types that implement `BoundedArbitrary`
/// (rather than `Arbitrary`) that automatic harnesses generate, e.g. `Vec<T>` or `String`.
/// Verification results for functions with such arguments are only valid up to this bound.
/// This is smaller than the slice/str bounds since `BoundedArbitrary` values are heap
/// allocated, and for `String` additionally involve UTF-8 reasoning; a bound of 8 already
/// makes simple `String` harnesses exceed Kani's default 60s harness timeout.
pub const AUTOHARNESS_BOUNDED_ARBITRARY_BOUND: u64 = 4;

/// The start of the description of the cover that automatic harnesses place before the call to
/// the function under test. kani-driver reports a harness whose cover no input reaches as vacuous.
pub const AUTOHARNESS_VACUITY_COVER_PREFIX: &str = "autoharness: a generated input reaches ";

/// The property class of the covers of footprint contracts (`kani::internal::footprint_cover`),
/// which `kani::cover!` cannot produce: kani-driver relies on these covers only.
pub const FOOTPRINT_COVER_CLASS: &str = "aliasing_footprint_cover";

/// The start of the descriptions of the covers that the aliasing checks place before and after
/// each call that a footprint stub replaces (`-Z aliasing-footprints`), and at the start and the
/// return of each footprint stub, followed by the call site. kani-driver fails a harness where an
/// execution reaches a site and none returns from it: the stub's postcondition then holds for none
/// of the values it produces, and every check after the call holds vacuously.
pub const FOOTPRINT_CALL_COVER_PREFIX: &str = "aliasing footprints: an execution reaches the call ";
pub const FOOTPRINT_RETURN_COVER_PREFIX: &str =
    "aliasing footprints: an execution returns from the call ";

/// The starts of the descriptions of the covers in every proof of a footprint
/// (`proof_for_contract` of a function with `#[kani::footprint]`), at the return of the
/// top-level call of the function, each followed by the symbol name of the function's
/// instantiation in backquotes: an execution returns from the call, and an execution whose
/// pointer arguments were each alone in their allocations, at their starts, each allocation
/// ending where the pointee or the footprint's last range in it ends, returns from it. With
/// `-Z aliasing-footprints-ungated`, a footprint stub of an instantiation counts only if a proof
/// that verified in the same run satisfied both covers of that instantiation: a proof that never
/// returns from the function checks nothing, and the placement check of a stub's call accepts one
/// pointer argument per allocation (the separate-allocations case) only because the proof had
/// such a call, past its precondition.
pub const FOOTPRINT_PROOF_RETURN_COVER_PREFIX: &str =
    "aliasing footprints: the proof returns from the call of ";
pub const FOOTPRINT_PROOF_SEPARATE_COVER_PREFIX: &str = "aliasing footprints: the proof returns \
     from a call with each pointer argument alone in its allocation of ";

/// The start of the description of the cover, at the return of a footprint proof's top-level
/// call, of an execution whose keeps' check counted two or more kept new borrows below a reference
/// the body created (`watched_fp_kept_below_one`), whatever that reference's permission; followed
/// by the instantiation as in the covers above. The stub theorem covers at most one such keep per
/// instance: the record counts the instantiation as below-one only where this cover is
/// unsatisfiable or unreachable.
pub const FOOTPRINT_PROOF_KEPT_BELOW_ONE_COVER_PREFIX: &str = "aliasing footprints: the proof \
     returns from a call whose keeps put two or more new borrows below one reference the body \
     created, of ";

/// The cover that a footprint's proof reaches where it gave every static the program may write any
/// value at the top-level call of its target (`kani::mem::havoc_statics`, in the ungated mode). The
/// record counts a proof with a `static` source only where this cover is satisfied.
pub const FOOTPRINT_PROOF_STATIC_HAVOC_COVER: &str =
    "aliasing footprints: the proof gave every writable static any value at the top-level call";

/// The start of the description of the cover, at the same return, of an execution with the
/// harness's own pointers (none that the generated pointer harness put in its buffer) that the
/// separate cover's condition does not hold for: a pointer argument shares its allocation, does
/// not start it, is not the whole of it, has an empty pointee, or points into a global; followed
/// by the instantiation as in the covers above. With `-Z aliasing-footprints-ungated`, the
/// separate-allocations case counts a proof only if this cover is unsatisfiable or unreachable
/// for the instantiation: the stub theorem's premise is an execution with the caller's values
/// whose pointers are each alone in a tight allocation, and the proof gives one for every value
/// its harness covers only if each of those executions is one.
pub const FOOTPRINT_PROOF_NOT_SEPARATE_COVER_PREFIX: &str = "aliasing footprints: the proof \
     returns from a call with the harness's own pointers, one of which is not alone at the start \
     of an allocation that ends where its pointee or the footprint's last range in it ends, of ";

/// The starts of the descriptions of the covers of the generated-placement case (the generated
/// pointer harness), each followed by a size `N`, " bytes: ", and an instantiation as in the covers
/// above: after each call of the function in a generated pointer harness of `N` bytes, an execution
/// returns from it; and at a footprint stub's placement check, an execution's placement is covered
/// only by a generated proof of `N` bytes. With `-Z aliasing-footprints-ungated`, a stub whose
/// placement relies on a generated proof counts only if a proof that verified, with a generated
/// harness of at least that size, returned from a call of that instantiation.
pub const FOOTPRINT_PROOF_GENERATED_COVER_PREFIX: &str =
    "aliasing footprints: the generated proof returns from a call with generated pointers of ";
pub const FOOTPRINT_STUB_GENERATED_COVER_PREFIX: &str =
    "aliasing footprints: the footprint stub relies on a generated proof of ";
/// What follows the size in the covers of the generated-placement case.
pub const FOOTPRINT_GENERATED_COVER_BYTES: &str = " bytes: ";
/// The start of the description of the covers of the placements of a generated pointer harness:
/// after each call of the function in a generated pointer harness of `N` bytes, an execution whose
/// generated pointers in the buffer have one of the relative placements that the window admits
/// returns from it; followed by `N`, " bytes: ", the instantiation as in the covers above, and
/// `FOOTPRINT_PLACEMENT_COVER_INDEX` with the placement's number and their count. With
/// `-Z aliasing-footprints-ungated`, a generated proof counts for the instantiation only if every
/// one of its placements is covered: a precondition can cut the executions of a placement (one
/// that asks for more bytes than the buffer has, say), whose caller's executions it accepts.
pub const FOOTPRINT_PROOF_PLACEMENT_COVER_PREFIX: &str = "aliasing footprints: the generated proof returns from a call with generated pointers at a \
     placement of ";
/// What separates the instantiation from the placement's number in the placement covers.
pub const FOOTPRINT_PLACEMENT_COVER_INDEX: &str = ", placement ";
/// The description of the cover before each query of Kani's memory predicates (`is_allocated`)
/// in a codegen unit with a generated pointer harness: the query asks about bytes past the window
/// of the harness's buffer. With `-Z aliasing-footprints-ungated`, a generated proof in whose
/// results it is satisfied counts for no instantiation: the buffer's extent is not a caller's,
/// and a clause that sees it can cut, at a placement, executions that a caller's state runs.
pub const FOOTPRINT_PROOF_EXTENT_COVER: &str = "aliasing footprints: a memory predicate asks \
     about memory past the window of the generated pointer harness's buffer";
/// The description of the second cover before each such query: the query asks about bytes
/// outside the live allocation its pointer points into. With `-Z aliasing-footprints-ungated`, a
/// generated proof in whose results it is satisfied counts for no instantiation, for the
/// separate-allocations case too: the separate cover asks for allocations that end where their
/// pointees do, which a caller's need not, so a clause that sees past one can cut executions that
/// a caller's state runs.
pub const FOOTPRINT_PROOF_OUTSIDE_COVER: &str = "aliasing footprints: a memory predicate asks \
     about memory outside the allocation its pointer points into";

/// The descriptions of the cover at the start of the harness of every footprint proof
/// (`proof_for_contract` of a function with `#[kani::footprint]`), and of the cover where the
/// proof's end check runs at a top-level call of the function, outside specification mode:
/// kani-driver fails a harness that has the first cover and no execution that satisfies the second
/// (even if the harness expects a panic). Such a proof checks no footprint: the harness calls the
/// function only inside a contract clause, which runs its original body, or on no path that
/// returns from the call.
pub const FOOTPRINT_PROOF_HARNESS_COVER: &str =
    "aliasing footprints: the harness of a footprint proof starts";
pub const FOOTPRINT_PROOF_CHECK_COVER: &str =
    "aliasing footprints: the proof checks the footprint at a call of the function";

/// The start of the description of the cover at the start of each footprint stub, followed by
/// the symbol name of the instantiation it replaces in backquotes: with
/// `-Z aliasing-footprints-ungated`, kani-driver asks the proof record for each instantiation
/// that the harness's results name.
pub const FOOTPRINT_STUB_COVER_PREFIX: &str = "aliasing footprints: the harness uses the footprint \
     stub of ";

/// The description of the cover that `kani::internal::contract_check_mode` reaches when a
/// `proof_for_contract` harness starts the contract check. kani-driver reports a harness whose
/// cover no execution reaches as vacuous, and hides the cover otherwise.
pub const CONTRACT_VACUITY_COVER: &str =
    "proof_for_contract: an execution reaches the contract check";

/// The description of the cover that the check of a contract reaches after it assumes the
/// precondition, right before it runs the body (see `kani::internal::contract_precondition_holds`).
/// kani-driver reports a harness that reaches the check but not this cover as vacuous: no input
/// of the harness satisfies the precondition, so the check checks nothing. It hides the cover
/// otherwise.
pub const CONTRACT_PRECONDITION_COVER: &str =
    "proof_for_contract: an execution satisfies the precondition of the contract";

/// The structure of `.kani-metadata.json` files, which are emitted for each crate
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct KaniMetadata {
    /// The crate name from which this metadata was extracted.
    pub crate_name: String,
    /// The proof harnesses (`#[kani::proof]`) found in this crate.
    pub proof_harnesses: Vec<HarnessMetadata>,
    /// The features found in this crate that Kani does not support.
    /// (These general translate to `assert(false)` so we can still attempt verification.)
    pub unsupported_features: Vec<UnsupportedFeature>,
    /// If crates are built in test-mode, then test harnesses will be recorded here.
    pub test_harnesses: Vec<HarnessMetadata>,
    /// The functions with contracts in this crate
    pub contracted_functions: Vec<ContractedFunction>,
    /// Metadata for the `autoharness` subcommand
    pub autoharness_md: Option<AutoHarnessMetadata>,
    /// Whether the compiler ran the ungated mode of footprint contracts
    /// (`aliasing-footprints-ungated` among its unstable features). Only kani-driver's
    /// `-Z aliasing-footprints-ungated` runs the proof record that the mode relies on, so the
    /// driver rejects a crate compiled in the mode without it (the compiler's own arguments can
    /// come from `RUSTFLAGS`).
    #[serde(default)]
    pub footprints_ungated: bool,
    /// The Kani compiler options that the compiler ran with: every option that reached it through
    /// `-C llvm-args`, whatever passed it (kani-driver, `RUSTFLAGS`, cargo's configuration), as
    /// the compiler split them. In the ungated mode of footprint contracts the driver compares
    /// them with the options it passed itself: a difference keeps the footprint stubs gated, so
    /// that no compiler option the driver did not choose can weaken the proofs it counts.
    #[serde(default)]
    pub kani_compiler_args: Vec<String>,
    /// The environment variables that the compiler read and that were set, with their values
    /// (lossily, if they are not valid Unicode): the compiler reads its environment through one
    /// reader, which records them. In the ungated mode of footprint contracts the driver accepts
    /// only those that cannot change the code that the compiler builds.
    #[serde(default)]
    pub kani_compiler_env: BTreeMap<String, String>,
}

/// For the autoharness subcommand, all of the user-defined functions we found,
/// which are "chosen" if we generated an automatic harness for them, and "skipped" otherwise.
/// We use ordered data structures so that the metadata is in alphabetical order.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AutoHarnessMetadata {
    /// Functions we generated automatic harnesses for.
    pub chosen: BTreeSet<String>,
    /// Map function names to the reason why we did not generate an automatic harness for that function.
    pub skipped: BTreeMap<String, AutoHarnessSkipReason>,
}

/// Reasons that Kani does not generate an automatic harness for a function.
#[derive(Debug, Clone, Serialize, Deserialize, Display, EnumString)]
pub enum AutoHarnessSkipReason {
    /// A `#[rustc_comptime]` function, which rustc only lets const items, statics and const
    /// blocks call; a harness calling it would not be a program rustc accepts.
    #[strum(serialize = "Can only be called at compile time")]
    Comptime,
    /// The function is generic and autoharness could not find a monomorphic instantiation to
    /// verify. The payload gives the specific reason (e.g. const generic parameters, or trait
    /// bounds that no candidate type satisfies).
    #[strum(serialize = "Generic Function")]
    GenericFn(String),
    /// A Kani-internal function: already a harness, implementation of a Kani associated item or Kani contract instrumentation functions).
    #[strum(serialize = "Kani implementation")]
    KaniImpl,
    /// At least one of the function's arguments does not implement kani::Arbitrary
    /// (The Vec<(String, String)> contains the list of (name, type) tuples for each argument that does not implement it
    #[strum(serialize = "Missing Arbitrary implementation for argument(s)")]
    MissingArbitraryImpl(Vec<(String, String)>),
    /// The function does not have a body.
    #[strum(serialize = "The function does not have a body")]
    NoBody,
    /// The function's arguments are only supported with bounded nondeterministic values, and
    /// the user did not pass --bounded-arguments.
    /// (The Vec<(String, String)> contains the list of (name, type) tuples for each such argument.)
    #[strum(serialize = "Requires --bounded-arguments for argument(s)")]
    RequiresBoundedArguments(Vec<(String, String)>),
    /// The function's body contains an explicit tail call (`become`), which Kani does not support
    /// (c.f. https://github.com/model-checking/kani/issues/5131).
    #[strum(serialize = "Explicit tail calls are not supported")]
    UnsupportedTailCall,
    /// The function is a C-variadic whose calling convention Kani cannot model, e.g.
    /// `unsafe extern "sysv64" fn(_: ...)`.
    #[strum(serialize = "Unsupported variadic calling convention")]
    UnsupportedVariadic,
    /// The function doesn't match the user's provided filters.
    #[strum(serialize = "Did not match provided filters")]
    UserFilter,
}
#[derive(Debug, Clone, Serialize, Deserialize, Eq, PartialEq, PartialOrd, Ord)]
pub struct ContractedFunction {
    /// The fully qualified name the user gave to the function (i.e. includes the module path).
    pub function: String,
    /// The (currently full-) path to the file this function was declared within.
    pub file: String,
    /// The pretty names of the proof harnesses (`#[kani::proof_for_contract]`) for this function
    pub harnesses: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UnsupportedFeature {
    // We could replace this with an enum: https://github.com/model-checking/kani/issues/1765
    /// A string identifying the feature.
    pub feature: String,
    /// A list of locations (file, line) where this unsupported feature can be found.
    pub locations: HashSet<Location>,
}

/// The location in a file
#[derive(Clone, Debug, Deserialize, Eq, Hash, PartialEq, Serialize)]
pub struct Location {
    pub filename: String,
    pub start_line: u64,
}

/// We stub artifacts with the path to a KaniMetadata file.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompilerArtifactStub {
    pub metadata_path: PathBuf,
}

/// Strip a crate's name from an absolute item path, restoring the crate-relative
/// form Kani uses in `kani list`, harness names, and stub targets. Since
/// rust-lang/rust#149401, `def_path_str` prefixes the local crate name at
/// *every* local path component, so it appears not just at the start
/// (`my_crate::f`) but also inside qualifiers and generic args
/// (`<my_crate::T as my_crate::Tr>::m`, `f::<my_crate::T>`). Remove `<crate>::`
/// at each path-component boundary (start of string or after a non-identifier
/// char) so these become `f`, `<T as Tr>::m`, `f::<T>`. Paths of other crates
/// are unaffected.
///
/// Every producer of item names that a consumer joins by name (the compiler's
/// metadata and the `scanner` tool's CSVs) must go through this one function,
/// so the two never disagree.
pub fn strip_crate_prefix(name: &str, krate: &str) -> String {
    let needle = format!("{krate}::");
    if !name.contains(&needle) {
        return name.to_string();
    }
    let mut out = String::with_capacity(name.len());
    let mut rest = name;
    // The previous char in the input, used to decide whether a `<crate>::` here
    // is a crate-root *qualifier* (droppable) or a path *continuation* segment
    // (a module/item that happens to share the crate's name, which must be
    // kept). A qualifier appears at the start or after a type/path delimiter
    // (`<`, `,`, ` `, `&`, `*`, `(`, `[`, ...); a continuation appears after
    // `::`. So drop `<crate>::` only when the previous char is neither part of
    // an identifier nor `:`. After dropping, pretend the previous char is `:`
    // so an immediately following same-named segment is treated as a
    // continuation (e.g. `main::main::{closure#0}` -> `main::{closure#0}`).
    let mut prev: Option<char> = None;
    loop {
        let at_qualifier = match prev {
            None => true,
            Some(c) => !c.is_alphanumeric() && c != '_' && c != ':',
        };
        if at_qualifier && rest.starts_with(&needle) {
            rest = &rest[needle.len()..];
            prev = Some(':');
            continue;
        }
        let Some(ch) = rest.chars().next() else { break };
        out.push(ch);
        prev = Some(ch);
        rest = &rest[ch.len_utf8()..];
    }
    out
}

#[cfg(test)]
mod tests {
    use super::strip_crate_prefix;

    /// The prefix is dropped only at a path-component boundary, including inside a
    /// `<T as Trait>` qualifier; a segment that merely shares the crate's name stays.
    #[test]
    fn strips_crate_root_qualifiers_only() {
        let cases = [
            (
                "core",
                "<char as core::ascii::AsciiExt>::is_ascii",
                "<char as ascii::AsciiExt>::is_ascii",
            ),
            ("core", "core::core_simd::vector::Simd", "core_simd::vector::Simd"),
            ("core", "ptr::align_offset", "ptr::align_offset"),
            ("core", "alloc::vec::Vec", "alloc::vec::Vec"),
            ("my_crate", "<my_crate::T as my_crate::Tr>::m", "<T as Tr>::m"),
            ("my_crate", "f::<my_crate::T>", "f::<T>"),
        ];
        for (krate, name, expected) in cases {
            assert_eq!(strip_crate_prefix(name, krate), expected, "{name}");
        }
    }

    /// Not idempotent, by design: a second application would eat a continuation
    /// segment. Callers must apply it exactly once, to a raw `def_path_str`.
    #[test]
    fn strips_one_qualifier_per_boundary() {
        assert_eq!(strip_crate_prefix("main::main::{closure#0}", "main"), "main::{closure#0}");
        assert_eq!(strip_crate_prefix("core::core::foo", "core"), "core::foo");
    }
}
