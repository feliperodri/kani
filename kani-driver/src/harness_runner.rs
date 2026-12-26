// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

use anyhow::Result;
use kani_metadata::{ArtifactType, FootprintProof, HarnessKind, HarnessMetadata};
use rayon::prelude::*;
use std::fs::File;
use std::io::{IsTerminal, Write};
use std::path::Path;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

use crate::args::OutputFormat;
use crate::call_cbmc::{ExitStatus, PreparationFailure, VerificationResult, VerificationStatus};
use crate::progress_indicator::ProgressIndicator;
use crate::project::Project;
use crate::session::{BUG_REPORT_URL, KaniSession};
use crate::util::alter_extension;

use std::env::current_dir;
use std::path::PathBuf;

pub(crate) const NO_HARNESSES_FOUND: &str =
    "No proof harnesses (functions with #[kani::proof]) were found to verify.";

/// A HarnessRunner is responsible for checking all proof harnesses. The data in this structure represents
/// "background information" that the controlling driver (e.g. cargo-kani or kani) computed.
///
/// This struct is basically just a nicer way of passing many arguments to [`Self::check_all_harnesses`]
pub(crate) struct HarnessRunner<'sess, 'pr> {
    /// The underlying kani session
    pub sess: &'sess KaniSession,
    /// The project under verification.
    pub project: &'pr Project,
}

/// The result of checking a single harness. This both hangs on to the harness metadata
/// (as a means to identify which harness), and provides that harness's verification result.
pub(crate) struct HarnessResult<'pr> {
    pub harness: &'pr HarnessMetadata,
    pub result: VerificationResult,
}

/// The outcome of a footprint proof for the ungated mode's record (`check_harness`): its
/// verdict (a `should_panic` proof counts as failed: Kani ends an execution at a panic, so the
/// proof checked nothing after it), and the instantiations of the function (by symbol name) for
/// which it satisfied each of its two covers, an execution that returns from the call and one
/// whose pointer arguments were each alone in their allocations, at their starts, each allocation
/// ending where the pointee or the footprint's last range in it ends, that returns from it
/// (`kani_metadata::FOOTPRINT_PROOF_RETURN_COVER_PREFIX`, `FOOTPRINT_PROOF_SEPARATE_COVER_PREFIX`).
/// The second counts for no instantiation if a memory predicate asked about memory outside an
/// allocation (`kani_metadata::FOOTPRINT_PROOF_OUTSIDE_COVER`), and only for those whose every
/// execution with the harness's own pointers that returns from the call satisfies its condition
/// (`kani_metadata::FOOTPRINT_PROOF_NOT_SEPARATE_COVER_PREFIX` unsatisfiable or unreachable,
/// `all_separate`).
#[derive(Clone, Debug)]
pub(crate) struct FootprintProofRecord {
    status: VerificationStatus,
    should_panic: bool,
    returned: std::collections::BTreeMap<String, String>,
    separate: std::collections::BTreeMap<String, String>,
    /// The instantiations whose covers of an execution with the harness's own pointers that the
    /// separate cover's condition fails for (`FOOTPRINT_PROOF_NOT_SEPARATE_COVER_PREFIX`) exist
    /// and are all unsatisfiable or unreachable (`footprint_covers_never_satisfied`).
    all_separate: std::collections::BTreeSet<String>,
    /// For each instantiation a call of which with generated pointers returned
    /// (`FOOTPRINT_PROOF_GENERATED_COVER_PREFIX`), the size of the generated harness: the proof is
    /// a generated one, which the separate-allocations case (one pointer per allocation) asks for.
    generated: std::collections::BTreeMap<String, u64>,
    /// The same, where the proof also ran every placement of its generated pointers and its memory
    /// predicates asked about no memory past the window (`footprint_placements_covered`): what the
    /// generated-placement case (several pointers in the window) asks for. The separate-allocations
    /// case rests on the harness's own allocations, whose executions neither check removes (the
    /// separate cover asks for their extents).
    placed: std::collections::BTreeMap<String, u64>,
    /// The instantiations whose covers of an execution that keeps two or more new borrows below a
    /// reference the body created (`FOOTPRINT_PROOF_KEPT_BELOW_ONE_COVER_PREFIX`) exist and are all
    /// unsatisfiable or unreachable: the stub theorem's bound of one such keep per instance holds.
    below_one: std::collections::BTreeSet<String>,
    /// Whether the proof gave every static the program may write any value at the top-level call
    /// of its target (`kani_metadata::FOOTPRINT_PROOF_STATIC_HAVOC_COVER` satisfied): the values a
    /// caller can leave there, whatever the harness wrote before the call. Every proof that returns
    /// from that call satisfies it in the ungated mode; the record counts no proof without it.
    static_havoc: bool,
}

/// The size and the instantiation (by symbol name, and its text for messages) in the covers of
/// the generated-placement case (`kani_metadata::FOOTPRINT_PROOF_GENERATED_COVER_PREFIX` and
/// `FOOTPRINT_STUB_GENERATED_COVER_PREFIX`) of `result` that are satisfied, or, if
/// `satisfied_only` is false, that are not shown unsatisfiable or unreachable.
fn footprint_generated_covers(
    result: &VerificationResult,
    prefix: &str,
    satisfied_only: bool,
) -> Vec<(u64, String, String)> {
    use crate::cbmc_output_parser::CheckStatus;
    let Ok(properties) = &result.results else { return vec![] };
    properties
        .iter()
        .filter(|property| property.is_footprint_cover_property())
        .filter(|property| {
            if satisfied_only {
                property.status == CheckStatus::Satisfied
            } else {
                !matches!(property.status, CheckStatus::Unsatisfiable | CheckStatus::Unreachable)
            }
        })
        .filter_map(|property| {
            let rest = property.description.strip_prefix(prefix)?;
            let (size, id) = rest.split_once(kani_metadata::FOOTPRINT_GENERATED_COVER_BYTES)?;
            let size: u64 = size.parse().ok()?;
            let name = id.strip_prefix('`')?.split('`').next()?;
            Some((size, name.to_string(), id.to_string()))
        })
        .collect()
}

/// The instantiations and sizes of the generated pointer harnesses of `result` whose every
/// placement cover (`kani_metadata::FOOTPRINT_PROOF_PLACEMENT_COVER_PREFIX`) is satisfied: for each
/// (size, symbol name), whether the covers numbered `0` to their count all are. A placement whose
/// executions a precondition cut entirely has its cover unsatisfied, and the proof does not stand
/// for it. None if a memory predicate asked about memory past the buffer's window
/// (`kani_metadata::FOOTPRINT_PROOF_EXTENT_COVER`): a precondition can then cut part of a
/// placement's executions by the buffer's extent.
fn footprint_placements_covered(
    result: &VerificationResult,
) -> std::collections::BTreeSet<(u64, String)> {
    use crate::cbmc_output_parser::CheckStatus;
    let Ok(properties) = &result.results else { return Default::default() };
    // A memory predicate asked about memory past the buffer's window, or outside an
    // allocation: no instantiation counts.
    if footprint_cover_satisfied(result, kani_metadata::FOOTPRINT_PROOF_EXTENT_COVER)
        || footprint_cover_satisfied(result, kani_metadata::FOOTPRINT_PROOF_OUTSIDE_COVER)
    {
        return Default::default();
    }
    // For each (size, instantiation): the count the covers give, the numbers satisfied (a set:
    // two calls of one instantiation give covers with the same description), and whether the
    // counts agree.
    type Placements = (usize, std::collections::BTreeSet<usize>, bool);
    let mut seen: std::collections::BTreeMap<(u64, String), Placements> = Default::default();
    for property in properties.iter().filter(|property| property.is_footprint_cover_property()) {
        let Some(rest) = property
            .description
            .strip_prefix(kani_metadata::FOOTPRINT_PROOF_PLACEMENT_COVER_PREFIX)
        else {
            continue;
        };
        let Some((size, rest)) = rest.split_once(kani_metadata::FOOTPRINT_GENERATED_COVER_BYTES)
        else {
            continue;
        };
        let Some((id, numbers)) = rest.rsplit_once(kani_metadata::FOOTPRINT_PLACEMENT_COVER_INDEX)
        else {
            continue;
        };
        let (Ok(size), Some((number, total))) = (size.parse::<u64>(), numbers.split_once(" of "))
        else {
            continue;
        };
        let (Some(name), Ok(number), Ok(total)) = (
            id.strip_prefix('`').and_then(|id| id.split('`').next()),
            number.parse::<usize>(),
            total.parse::<usize>(),
        ) else {
            continue;
        };
        let entry =
            seen.entry((size, name.to_string())).or_insert((total, Default::default(), true));
        if entry.0 != total || number >= total {
            entry.2 = false;
        }
        if property.status == CheckStatus::Satisfied {
            entry.1.insert(number);
        }
    }
    seen.into_iter()
        .filter(|(_, (total, satisfied, consistent))| {
            // Every number below the count satisfied (the set holds no other).
            *consistent && *total > 0 && satisfied.len() == *total
        })
        .map(|(key, _)| key)
        .collect()
}

/// Whether some footprint cover of `result` with the description `description` is satisfied
/// (`kani_metadata::FOOTPRINT_PROOF_EXTENT_COVER`, `FOOTPRINT_PROOF_OUTSIDE_COVER`).
fn footprint_cover_satisfied(result: &VerificationResult, description: &str) -> bool {
    use crate::cbmc_output_parser::CheckStatus;
    let Ok(properties) = &result.results else { return false };
    properties.iter().any(|property| {
        property.is_footprint_cover_property()
            && property.status == CheckStatus::Satisfied
            && property.description == description
    })
}

/// For each instantiation that a generated proof in `result` returned from a call of, the largest
/// size of its generated harness; with `placements`, only for the (size, instantiation) pairs in
/// it (`footprint_placements_covered`).
fn generated_sizes(
    result: &VerificationResult,
    placements: Option<&std::collections::BTreeSet<(u64, String)>>,
) -> std::collections::BTreeMap<String, u64> {
    footprint_generated_covers(result, kani_metadata::FOOTPRINT_PROOF_GENERATED_COVER_PREFIX, true)
        .into_iter()
        .filter(|(size, name, _)| {
            placements.is_none_or(|placements| placements.contains(&(*size, name.clone())))
        })
        .fold(std::collections::BTreeMap::new(), |mut sizes, (size, name, _)| {
            let entry = sizes.entry(name).or_insert(0);
            *entry = (*entry).max(size);
            sizes
        })
}

/// Whether an unstable feature keeps every check and every execution of the footprint proofs and
/// of the harnesses that rely on them, for the ungated mode (`footprint_run_weakened`). The match
/// has no wildcard: a new feature cannot be added without deciding here.
fn footprint_feature_keeps_checks(feature: kani_metadata::UnstableFeature) -> bool {
    use kani_metadata::UnstableFeature as F;
    match feature {
        F::AliasingChecks
        | F::AliasingFootprints
        | F::AliasingFootprintsUngated
        | F::FunctionContracts
        | F::Stubbing
        | F::UnstableOptions
        | F::LoopContracts
        | F::UninitChecks
        | F::ValidValueChecks
        | F::MemPredicates
        | F::FloatLib
        | F::ConcretePlayback
        | F::ExportJson
        | F::GenC
        // It runs the formatting code of the print macros, which is skipped otherwise.
        | F::PrintFormatting => true,
        F::AsyncLib
        | F::Autoharness
        | F::CFfi
        | F::GhostState
        | F::Lean
        | F::RestrictVtable
        | F::SourceCoverage
        | F::Quantifiers => false,
    }
}

/// The first of the CBMC arguments that is not among those that keep every check and every
/// execution, if one is not: an allowlist, with their values. An argument is read as CBMC reads
/// it, with one leading dash or two, and a value after `=` or as the next argument; an option
/// whose value is missing is named itself.
fn cbmc_arg_outside_allowlist(args: &[std::ffi::OsString]) -> Option<String> {
    // Options that take a value.
    const WITH_VALUE: [&str; 7] = [
        "object-bits",
        "unwind",
        "unwindset",
        "sat-solver",
        "external-sat-solver",
        "verbosity",
        "max-field-sensitivity-array-size",
    ];
    // Options without one: solvers, output, and options that add checks.
    const FLAGS: [&str; 31] = [
        "slice-formula",
        "drop-unused-functions",
        "trace",
        "compact-trace",
        "beautify",
        "json-ui",
        "validate-goto-model",
        "validate-ssa-equation",
        "unwinding-assertions",
        "z3",
        "cvc4",
        "cvc5",
        "bitwuzla",
        "boolector",
        "yices",
        "mathsat",
        "smt2",
        "malloc-may-fail",
        "malloc-fail-null",
        "bounds-check",
        "pointer-check",
        "memory-leak-check",
        "div-by-zero-check",
        "signed-overflow-check",
        "unsigned-overflow-check",
        "pointer-overflow-check",
        "conversion-check",
        "undefined-shift-check",
        "float-overflow-check",
        "nan-check",
        "pointer-primitive-check",
    ];
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        let Some(arg) = arg.to_str() else { return Some(arg.to_string_lossy().into_owned()) };
        let option = arg.trim_start_matches('-');
        if option.len() == arg.len() {
            // A file or a value with no option before it.
            return Some(arg.to_string());
        }
        let (name, inline) = match option.split_once('=') {
            Some((name, value)) => (name, Some(value)),
            None => (option, None),
        };
        if WITH_VALUE.contains(&name) {
            if inline.is_none() && args.next().is_none() {
                return Some(arg.to_string());
            }
        } else if !(FLAGS.contains(&name) && inline.is_none()) {
            return Some(arg.to_string());
        }
    }
    None
}

/// How the Kani compiler options that a compiler ran with (`KaniMetadata::kani_compiler_args`)
/// differ from those that Kani passed it (`Project::passed_kani_compiler_args`), if they do, for
/// the ungated mode (`footprint_run_weakened`): compared as multisets, since the build decides
/// their order. Names the first option the compiler ran with that Kani did not pass, or else the
/// first that Kani passed and the compiler did not run with.
fn kani_compiler_args_difference(ran: &[String], passed: &[String]) -> Option<String> {
    let mut unmatched: std::collections::HashMap<&str, usize> = std::collections::HashMap::new();
    for arg in passed {
        *unmatched.entry(arg.as_str()).or_default() += 1;
    }
    for arg in ran {
        match unmatched.get_mut(arg.as_str()) {
            Some(count) if *count > 0 => *count -= 1,
            _ => {
                return Some(format!(
                    "the compiler that built the harness's crate ran with the Kani compiler \
                     option `{arg}`, which Kani did not pass itself {CACHED_BUILD_NOTE}"
                ));
            }
        }
    }
    passed.iter().find(|arg| unmatched.get(arg.as_str()).is_some_and(|count| *count > 0)).map(
        |arg| {
            format!(
                "the compiler that built the harness's crate ran without the Kani compiler \
                 option `{arg}`, which Kani passes {CACHED_BUILD_NOTE}"
            )
        },
    )
}

/// Where the compiler's record of a crate's build differs from this run's: the build may be an
/// earlier run's, which cargo reuses.
const CACHED_BUILD_NOTE: &str = concat!(
    "(a build that cargo reuses keeps the settings of the run that made it: ",
    "`--force-build` builds it again)"
);

/// The environment variables that the compiler may read in the ungated mode of footprint
/// contracts, with any value: each one changes only what the compiler logs or prints, never the
/// code it builds.
const COMPILER_ENV_WITHOUT_CODEGEN: [&str; 4] = [
    // The directives of the compiler's log.
    "KANI_LOG",
    // Prints the statistics of the codegen cache.
    "CACHE_STATS",
    // Writes the reachability graph to a file (debug builds of the compiler only).
    "KANI_REACH_DEBUG",
    // Tunes glibc's allocator (kani-driver sets it for the processes it starts).
    "GLIBC_TUNABLES",
];

/// The first environment variable that a compiler read and that was set
/// (`KaniMetadata::kani_compiler_env`) other than those that cannot change the code it builds
/// (`COMPILER_ENV_WITHOUT_CODEGEN`), if there is one, for the ungated mode
/// (`footprint_run_weakened`).
fn kani_compiler_env_difference(
    env: &std::collections::BTreeMap<String, String>,
) -> Option<String> {
    env.keys().find(|name| !COMPILER_ENV_WITHOUT_CODEGEN.contains(&name.as_str())).map(|name| {
        format!(
            "the compiler that built the harness's crate read the environment variable `{name}`, \
             which can change the code it builds {CACHED_BUILD_NOTE}"
        )
    })
}

/// The instantiations named after `prefix` (their symbol names in backquotes, then their paths)
/// by the footprint covers of `result` (`kani_metadata::FOOTPRINT_COVER_CLASS`, which
/// `kani::cover!` cannot produce) that are satisfied, or, if `satisfied_only` is false, that
/// exist: each symbol name with the text that follows the prefix, for messages.
fn footprint_cover_instances(
    result: &VerificationResult,
    prefix: &str,
    satisfied_only: bool,
) -> std::collections::BTreeMap<String, String> {
    let Ok(properties) = &result.results else { return Default::default() };
    properties
        .iter()
        .filter(|property| property.is_footprint_cover_property())
        .filter(|property| {
            !satisfied_only || property.status == crate::cbmc_output_parser::CheckStatus::Satisfied
        })
        .filter_map(|property| {
            let rest = property.description.strip_prefix(prefix)?;
            let name = rest.strip_prefix('`')?.split('`').next()?;
            Some((name.to_string(), rest.to_string()))
        })
        .collect()
}

/// The instantiations named after `prefix` by footprint covers of `result`, as in
/// `footprint_cover_instances`, for which there is such a cover and every one is shown
/// unsatisfiable or unreachable: no execution satisfies them. A cover that the run did not decide
/// (an undetermined status) counts as satisfied.
fn footprint_covers_never_satisfied(
    result: &VerificationResult,
    prefix: &str,
) -> std::collections::BTreeSet<String> {
    use crate::cbmc_output_parser::CheckStatus;
    let Ok(properties) = &result.results else { return Default::default() };
    let mut never: std::collections::BTreeMap<String, bool> = Default::default();
    for property in properties.iter().filter(|property| property.is_footprint_cover_property()) {
        let Some(rest) = property.description.strip_prefix(prefix) else { continue };
        let Some(name) = rest.strip_prefix('`').and_then(|rest| rest.split('`').next()) else {
            continue;
        };
        let unsatisfied =
            matches!(property.status, CheckStatus::Unsatisfiable | CheckStatus::Unreachable);
        *never.entry(name.to_string()).or_insert(true) &= unsatisfied;
    }
    never.into_iter().filter(|(_, never)| *never).map(|(name, _)| name).collect()
}

/// With `-Z aliasing-footprints-ungated`: the harnesses in batches such that every harness comes
/// after the footprint proofs it relies on (`HarnessMetadata::footprint_proofs`) that this run
/// verifies; a cycle, which Kani's contracts do not allow, ends in one last batch. Harnesses are
/// identified by their mangled names, which are unique, unlike pretty names.
fn footprint_proof_layers<'a>(harnesses: &[&'a HarnessMetadata]) -> Vec<Vec<&'a HarnessMetadata>> {
    let in_run: std::collections::HashSet<&str> =
        harnesses.iter().map(|harness| harness.mangled_name.as_str()).collect();
    let mut done: std::collections::HashSet<&str> = std::collections::HashSet::new();
    let mut remaining: Vec<&'a HarnessMetadata> = harnesses.to_vec();
    let mut layers = vec![];
    while !remaining.is_empty() {
        let (ready, later): (Vec<_>, Vec<_>) = remaining.into_iter().partition(|harness| {
            harness.footprint_proofs.iter().all(|proof| {
                !in_run.contains(proof.mangled_name.as_str())
                    || done.contains(proof.mangled_name.as_str())
            })
        });
        if ready.is_empty() {
            layers.push(later);
            break;
        }
        done.extend(ready.iter().map(|harness| harness.mangled_name.as_str()));
        layers.push(ready);
        remaining = later;
    }
    layers
}

/// The outcome of one unit of work run by [`run_until_abort`].
struct Completed<T> {
    payload: T,
    /// Whether this outcome should stop units that have not started yet.
    aborts: bool,
}

/// Restore input order over payloads tagged with the index they came from.
///
/// Units finish in whatever order the thread pool gets to them, so without this the results
/// would be reported in completion order and would differ run to run.
fn in_input_order<T>(mut tagged: Vec<(usize, T)>) -> Vec<T> {
    tagged.sort_by_key(|(idx, _)| *idx);
    tagged.into_iter().map(|(_, payload)| payload).collect()
}

/// Run `run_one` over `items` in parallel, keeping the payloads of units that completed even when
/// one of them aborts the run, and returning them in `items` order together with whether an abort
/// happened.
///
/// The abort is latched rather than raised through the `Err` channel, which stays reserved for
/// genuine errors. `try_for_each` surfaces only one `Err`, so signalling an abort that way would
/// let it displace a real failure raised by a sibling unit still in flight.
fn run_until_abort<I: Sync, T: Send>(
    items: &[I],
    run_one: impl Fn(&I) -> Result<Completed<T>> + Sync,
) -> Result<(Vec<T>, bool)> {
    let completed: Mutex<Vec<(usize, T)>> = Mutex::new(Vec::new());
    let aborted = AtomicBool::new(false);

    // One item per rayon job. Rayon's default splitter stops dividing a slice after about
    // `log2(threads)` unstolen splits and folds the remaining chunk sequentially on one worker,
    // so with `-j N` the tail of the run would degrade to a single worker holding dozens of
    // harnesses while the others sit idle. Harness run times vary by orders of magnitude, so
    // the only balanced unit of work is a single harness. See
    // <https://github.com/model-checking/kani/issues/4961>.
    items.par_iter().with_max_len(1).enumerate().try_for_each(|(idx, item)| -> Result<()> {
        // Best effort: a unit that has not started returns without running once it observes a
        // latched abort. The load is `Relaxed`, so a unit racing the store may still run; that
        // costs one extra unit of work and is not incorrect. Units already in flight finish and
        // record their payloads.
        if aborted.load(Ordering::Relaxed) {
            return Ok(());
        }

        let Completed { payload, aborts } = run_one(item)?;
        completed.lock().unwrap().push((idx, payload));

        if aborts {
            aborted.store(true, Ordering::Relaxed);
        }
        Ok(())
    })?;

    let payloads = in_input_order(completed.into_inner().unwrap());

    // Read after the parallel region has joined, which orders every store before this load.
    Ok((payloads, aborted.load(Ordering::Relaxed)))
}

/// What an automatic harness checks its function against, for the "Autoharness: Checking
/// function ..." message. A harness with a caveat does not check *all* possible inputs, so
/// qualify the message accordingly so it does not masquerade as exhaustive (c.f. the
/// "(bounded)" and "(refcount)" markers in the summary).
fn autoharness_inputs_description(harness: &HarnessMetadata) -> &'static str {
    match (harness.is_bounded, harness.has_refcount_caveat) {
        (false, false) => "all possible inputs",
        (true, false) => "all possible inputs (bounded for some arguments)",
        (false, true) => "all possible inputs (with finitely modeled Rc/Arc reference counts)",
        (true, true) => {
            "all possible inputs (bounded for some arguments, with finitely modeled Rc/Arc reference counts)"
        }
    }
}

/// Identify the worker on every line of a rendered verification result.
fn prefix_thread_lines(output: &str, thread_index: usize) -> String {
    let mut prefixed = output
        .lines()
        .map(|line| format!("Thread {thread_index}: {line}"))
        .collect::<Vec<_>>()
        .join("\n");
    if output.ends_with('\n') {
        prefixed.push('\n');
    }
    prefixed
}

impl<'pr> HarnessRunner<'_, 'pr> {
    /// Given a [`HarnessRunner`] (to abstract over how these harnesses were generated), this runs
    /// the proof-checking process for each harness in `harnesses`.
    pub(crate) fn check_all_harnesses(
        &self,
        harnesses: &'pr [&HarnessMetadata],
    ) -> Result<Vec<HarnessResult<'pr>>> {
        let sorted_harnesses = crate::metadata::sort_harnesses_by_loc(harnesses);

        // Determine if we should show progress indicator.
        //
        // Test stderr, not stdout: `ProgressBar::new` draws to stderr
        // (`ProgressDrawTarget::stderr()`), so gating on stdout meant
        // `kani --log-file log.txt > out.txt` from a terminal lost the progress bar
        // even though stderr was still interactive — the very case where redirecting
        // stdout makes the bar most useful. indicatif hides a non-terminal target
        // itself, so this is about not suppressing a bar that would render fine.
        let show_progress = self.sess.args.log_file.is_some()
            && !self.sess.args.common_args.quiet
            && std::io::stderr().is_terminal();

        // Create progress indicator
        let progress_indicator = ProgressIndicator::new(sorted_harnesses.len(), show_progress);

        let pool = self.sess.args.jobs().build_thread_pool()?;

        // With `-Z aliasing-footprints-ungated`, a harness that relies on footprint proofs
        // (`HarnessMetadata::footprint_proofs`) runs after them, and only counts as verified if
        // they verified (`check_harness`). Without it, one batch with no proof results.
        let ungated = self
            .sess
            .args
            .common_args
            .unstable_features
            .contains(kani_metadata::UnstableFeature::AliasingFootprintsUngated);
        // The compiler runs the mode only for this flag, which also runs the proof record that
        // the mode relies on: a crate that the compiler built in the mode without it (through the
        // compiler's own arguments, which `RUSTFLAGS` can set) is rejected, since its stubs' gate
        // checks pass with no record to check their proofs.
        if !ungated && self.project.metadata.iter().any(|md| md.footprints_ungated) {
            anyhow::bail!(
                "the compiler ran the ungated mode of footprint contracts, which only `{}` \
                 enables: pass that option to Kani instead of the compiler's own arguments",
                kani_metadata::UnstableFeature::AliasingFootprintsUngated.as_argument_string()
            );
        }
        let batches = if ungated {
            footprint_proof_layers(&sorted_harnesses)
        } else {
            vec![sorted_harnesses.clone()]
        };
        let mut proof_results: std::collections::HashMap<String, FootprintProofRecord> =
            std::collections::HashMap::new();
        let mut all_results = vec![];
        for batch in batches {
            let known = ungated.then_some(&proof_results);
            let run_result = pool.install(|| {
                run_until_abort(&batch, |harness| {
                    let goto_file =
                        self.project.get_harness_artifact(harness, ArtifactType::Goto).unwrap();

                    let result =
                        self.sess.check_harness(goto_file, self.project, harness, known)?;

                    // Update progress indicator if active
                    if progress_indicator.is_active() {
                        let succeeded = result.status == VerificationStatus::Success;
                        let timed_out = matches!(&result.results, Err(ExitStatus::Timeout));
                        progress_indicator.update_with_result(succeeded, timed_out);
                    }

                    let aborts =
                        self.sess.args.fail_fast && result.status == VerificationStatus::Failure;

                    Ok(Completed { payload: HarnessResult { harness, result }, aborts })
                })
            });
            // The `Err` channel carries genuine errors only, so any error propagates.
            let (results, aborted) = run_result?;
            for result in &results {
                let placements = footprint_placements_covered(&result.result);
                // A memory predicate asked about memory outside an allocation: the separate
                // cover's allocations end where their pointees do, which a caller's need not, so
                // the separate-allocations case does not count the proof either.
                let outside_asked = footprint_cover_satisfied(
                    &result.result,
                    kani_metadata::FOOTPRINT_PROOF_OUTSIDE_COVER,
                );
                proof_results.insert(
                    result.harness.mangled_name.clone(),
                    FootprintProofRecord {
                        status: result.result.status,
                        should_panic: result.harness.attributes.should_panic,
                        returned: footprint_cover_instances(
                            &result.result,
                            kani_metadata::FOOTPRINT_PROOF_RETURN_COVER_PREFIX,
                            true,
                        ),
                        separate: if outside_asked {
                            Default::default()
                        } else {
                            footprint_cover_instances(
                                &result.result,
                                kani_metadata::FOOTPRINT_PROOF_SEPARATE_COVER_PREFIX,
                                true,
                            )
                        },
                        all_separate: footprint_covers_never_satisfied(
                            &result.result,
                            kani_metadata::FOOTPRINT_PROOF_NOT_SEPARATE_COVER_PREFIX,
                        ),
                        generated: generated_sizes(&result.result, None),
                        placed: generated_sizes(&result.result, Some(&placements)),
                        below_one: footprint_covers_never_satisfied(
                            &result.result,
                            kani_metadata::FOOTPRINT_PROOF_KEPT_BELOW_ONE_COVER_PREFIX,
                        ),
                        static_havoc: footprint_cover_satisfied(
                            &result.result,
                            kani_metadata::FOOTPRINT_PROOF_STATIC_HAVOC_COVER,
                        ),
                    },
                );
            }
            all_results.extend(results);
            if aborted {
                break;
            }
        }

        // Finish progress indicator
        progress_indicator.finish();

        // Report in the order of `sorted_harnesses`, whatever the batches were.
        let position = |harness: &HarnessMetadata| {
            sorted_harnesses.iter().position(|h| std::ptr::eq(*h, harness)).unwrap_or(usize::MAX)
        };
        all_results.sort_by_key(|result| position(result.harness));
        Ok(all_results)
    }

    /// For `--only-instrument`: write each harness's goto binary, instrumented as
    /// [`Self::check_all_harnesses`] would before calling CBMC, to `<binary>.instrumented.out`.
    /// Returns each harness with its file, in the order verification would report them.
    pub(crate) fn instrument_all_harnesses<'h>(
        &self,
        harnesses: &[&'h HarnessMetadata],
    ) -> Result<Vec<(&'h HarnessMetadata, PathBuf)>> {
        let sorted_harnesses = crate::metadata::sort_harnesses_by_loc(harnesses);
        let pool = self.sess.args.jobs().build_thread_pool()?;
        let (instrumented, _) = pool.install(|| {
            run_until_abort(&sorted_harnesses, |harness| {
                let goto_file =
                    self.project.get_harness_artifact(harness, ArtifactType::Goto).unwrap();
                let output = alter_extension(goto_file, "instrumented.out");
                // A partly instrumented binary must not pass for a finished one.
                self.sess.instrument_model(goto_file, &output, self.project, harness).inspect_err(
                    |_| {
                        let _ = std::fs::remove_file(&output);
                    },
                )?;
                Ok(Completed { payload: (*harness, output), aborts: false })
            })
        })?;
        Ok(instrumented)
    }
}

impl KaniSession {
    fn process_output(
        &self,
        result: &VerificationResult,
        harness: &HarnessMetadata,
        thread_index: usize,
    ) {
        if self.should_print_output() {
            if self.args.output_into_files {
                self.write_output_to_file(result, harness);
            }

            let output = result.render(
                &self.args.output_format(),
                harness.attributes.should_panic,
                self.footprints_ungated(),
            );

            if rayon::current_num_threads() > 1 {
                self.emit_line(&prefix_thread_lines(&output, thread_index));
            } else {
                self.emit_line(&output);
            }
        }
    }

    /// Emit one line of harness output: to `--log-file` when one is configured, so the
    /// terminal is left to the progress indicator, and to stdout otherwise.
    ///
    /// `line` is emitted as given. Callers own any `Thread N:` prefix, so that the
    /// log file and stdout carry identical text.
    fn emit_line(&self, line: &str) {
        if let Some(ref log_file_path) = self.args.log_file {
            if let Err(e) = crate::log_file::append_line(log_file_path, line) {
                eprintln!("Failed to write to log file {}: {}", log_file_path.display(), e);
            }
        } else {
            println!("{line}");
        }
    }

    /// Whether the run is in the ungated mode of footprint contracts
    /// (`-Z aliasing-footprints-ungated`).
    fn footprints_ungated(&self) -> bool {
        self.args
            .common_args
            .unstable_features
            .contains(kani_metadata::UnstableFeature::AliasingFootprintsUngated)
    }

    fn should_print_output(&self) -> bool {
        !self.args.common_args.quiet && self.args.output_format() != OutputFormat::Old
    }

    fn write_output_to_file(&self, result: &VerificationResult, harness: &HarnessMetadata) {
        let target_dir = self.result_output_dir().unwrap();
        let file_name = target_dir.join(harness.pretty_name.clone());
        let path = Path::new(&file_name);
        let prefix = path.parent().unwrap();

        std::fs::create_dir_all(prefix).unwrap();
        let mut file = File::create(&file_name).unwrap();
        let file_output = result.render(
            &OutputFormat::Regular,
            harness.attributes.should_panic,
            self.footprints_ungated(),
        );

        if let Err(e) = writeln!(file, "{file_output}") {
            eprintln!(
                "Failed to write to file {}: {}",
                file_name.into_os_string().into_string().unwrap(),
                e
            );
        }
    }

    fn result_output_dir(&self) -> Result<PathBuf> {
        let target_dir = self.args.target_dir.clone().map_or_else(current_dir, Ok)?;
        Ok(target_dir.join("result_output_dir")) //Hardcode output to result_output_dir, may want to make it adjustable?
    }

    /// Run the verification process for a single harness: prepare its model `binary` for CBMC
    /// (in place), then run CBMC on it.
    ///
    /// A failure of the preparation is the harness's outcome ([`ExitStatus::PreparationFailed`]),
    /// not an error: one harness whose goto-instrument runs out of memory must not end the
    /// verification of the others, nor leave `--export-json` unfinished. Such a harness's status is
    /// [`VerificationStatus::Failure`].
    /// Verify `harness`. With `-Z aliasing-footprints-ungated`, `proof_results` holds the
    /// verdicts of the harnesses verified before it in this run, by mangled name: a harness that
    /// relies on footprint stubs counts as verified only if every proof of their functions
    /// verified, none of them is a `should_panic` harness, and, for each instantiation that one
    /// of its stubs replaces (the stubs' covers of `FOOTPRINT_STUB_COVER_PREFIX`), one of them
    /// satisfied both covers of that instantiation (`FootprintProofRecord`).
    pub(crate) fn check_harness(
        &self,
        binary: &Path,
        project: &Project,
        harness: &HarnessMetadata,
        proof_results: Option<&std::collections::HashMap<String, FootprintProofRecord>>,
    ) -> Result<VerificationResult> {
        let thread_index = rayon::current_thread_index().unwrap_or_default();
        self.print_harness_header(harness, thread_index);

        let preparation_start = Instant::now();
        let mut result = match self.prepare_model(binary, project, harness) {
            Ok(()) => self.with_timer(|| self.run_cbmc(binary, harness), "run_cbmc")?,
            Err(error) => VerificationResult::preparation_failure(
                PreparationFailure::from_error(&error),
                preparation_start.elapsed(),
            ),
        };

        // The proof record of footprint stubs: the stubs are only as sound as the proofs of
        // their footprints, which must have verified in this run, not as `should_panic`
        // harnesses, and, for each instantiation the harness's stubs replace, have returned from
        // a call of that instantiation with each pointer argument alone in its allocation.
        let mut unproved: Vec<&FootprintProof> = vec![];
        let mut panicking: Vec<&FootprintProof> = vec![];
        let mut uncovered: Vec<String> = vec![];
        let mut ungenerated: Vec<String> = vec![];
        // Instantiations whose proof would cover the call but for the keeps' bound: an execution
        // of the proof kept two or more new borrows below one reference the body created.
        let mut below_more: Vec<String> = vec![];
        let mut weakened: Option<String> = None;
        let mut user_stubbed = false;
        if let Some(known) = proof_results
            && result.status == VerificationStatus::Success
            && !harness.footprint_proofs.is_empty()
        {
            weakened = self.footprint_run_weakened(project);
            // The walk of the stubs' clauses (`stub_clause_effects`) reads the bodies rustc
            // built, not those that `#[kani::stub]` puts in their place.
            user_stubbed = !harness.attributes.stubs.is_empty();
            for proof in &harness.footprint_proofs {
                match known.get(&proof.mangled_name) {
                    Some(record) if record.should_panic => panicking.push(proof),
                    Some(record) if record.status == VerificationStatus::Success => {}
                    _ => unproved.push(proof),
                }
            }
            let stubbed = footprint_cover_instances(
                &result,
                kani_metadata::FOOTPRINT_STUB_COVER_PREFIX,
                false,
            );
            // Only the proofs whose pointers Kani generates count (`#[kani::pointer_harness]`,
            // which returned from a call of the instantiation with its generated pointers): a
            // proof harness that a user wrote decides the placements the proof covers.
            for (instance, text) in stubbed {
                let covered = harness.footprint_proofs.iter().any(|proof| {
                    known.get(&proof.mangled_name).is_some_and(|record| {
                        record.status == VerificationStatus::Success
                            && !record.should_panic
                            && record.static_havoc
                            && record.below_one.contains(&instance)
                            && record.generated.contains_key(&instance)
                            && record.returned.contains_key(&instance)
                            && record.separate.contains_key(&instance)
                            && record.all_separate.contains(&instance)
                    })
                });
                if !covered {
                    // The same proof but for the keeps' bound: the record's own reason, with its
                    // own message (`FOOTPRINT_PROOF_KEPT_BELOW_ONE_COVER_PREFIX`).
                    let below = harness.footprint_proofs.iter().any(|proof| {
                        known.get(&proof.mangled_name).is_some_and(|record| {
                            record.all_separate.contains(&instance)
                                && record.separate.contains_key(&instance)
                                && record.returned.contains_key(&instance)
                                && record.generated.contains_key(&instance)
                                && record.status == VerificationStatus::Success
                                && !record.should_panic
                                && record.static_havoc
                        })
                    });
                    if below {
                        below_more.push(text.clone());
                    }
                    uncovered.push(text);
                }
            }
            // The generated-placement case: a placement only a generated proof covers needs one
            // of at least that size that verified and returned from a call of the instantiation.
            for (size, instance, text) in footprint_generated_covers(
                &result,
                kani_metadata::FOOTPRINT_STUB_GENERATED_COVER_PREFIX,
                false,
            ) {
                let covered = harness.footprint_proofs.iter().any(|proof| {
                    known.get(&proof.mangled_name).is_some_and(|record| {
                        record.status == VerificationStatus::Success
                            && !record.should_panic
                            && record.static_havoc
                            && record.below_one.contains(&instance)
                            && record.placed.get(&instance).is_some_and(|n| *n >= size)
                    })
                });
                if !covered {
                    let below = harness.footprint_proofs.iter().any(|proof| {
                        known.get(&proof.mangled_name).is_some_and(|record| {
                            record.status == VerificationStatus::Success
                                && !record.should_panic
                                && record.static_havoc
                                && record.placed.get(&instance).is_some_and(|n| *n >= size)
                        })
                    });
                    if below {
                        below_more.push(format!("{text} ({size} bytes)"));
                    }
                    ungenerated.push(format!("{text} ({size} bytes)"));
                }
            }
        }
        if !unproved.is_empty()
            || !panicking.is_empty()
            || !uncovered.is_empty()
            || !ungenerated.is_empty()
            || weakened.is_some()
            || user_stubbed
        {
            result.status = VerificationStatus::Failure;
            result.failed_properties = crate::call_cbmc::FailedProperties::Other;
        }

        self.process_output(&result, harness, thread_index);
        let names = |proofs: &[&FootprintProof]| -> String {
            proofs
                .iter()
                .map(|proof| format!("`{}`", proof.pretty_name))
                .collect::<Vec<_>>()
                .join(", ")
        };
        if !unproved.is_empty() && !self.args.common_args.quiet {
            println!(
                "** GATED: the harness relies on footprint stubs whose proofs did not verify in \
                 this run: {}\n",
                names(&unproved)
            );
        }
        if !panicking.is_empty() && !self.args.common_args.quiet {
            println!(
                "** GATED: the harness relies on footprint stubs whose proofs are `should_panic` \
                 harnesses, which check nothing after the panic: {}\n",
                names(&panicking)
            );
        }
        if let Some(reason) = weakened
            && !self.args.common_args.quiet
        {
            println!(
                "** GATED: the harness relies on footprint stubs, and {reason}: the ungated \
                 mode counts no footprint proof from such a run\n"
            );
        }
        if user_stubbed && !self.args.common_args.quiet {
            println!(
                "** GATED: the harness relies on footprint stubs and replaces functions with \
                 `#[kani::stub]`, which the ungated mode's walk of the stubs' clauses does not \
                 see\n"
            );
        }
        // The instantiations that only the keeps' bound gates have their own message, below.
        ungenerated.retain(|text| !below_more.contains(text));
        uncovered.retain(|text| !below_more.contains(text));
        if !ungenerated.is_empty() && !self.args.common_args.quiet {
            println!(
                "** GATED: the harness relies on footprint stubs whose placement only a generated \
                 pointer harness covers, and no generated proof of that size that verified \
                 returned from a call of the instantiation with its pointers at each placement \
                 in the window, its memory predicates asking about no memory past the window: \
                 {}\n",
                ungenerated.join(", ")
            );
        }
        if !uncovered.is_empty() && !self.args.common_args.quiet {
            println!(
                "** GATED: the harness relies on footprint stubs of instantiations that no \
                 generated pointer harness (`#[kani::pointer_harness]`) that verified returned \
                 from, with each pointer argument alone at the start of its allocation, the \
                 allocation ending where its pointee or the footprint's last range in it ends, \
                 and no memory predicate asking about memory outside an allocation, and in \
                 which every execution with the harness's own pointers that returned had each of \
                 them so, with a pointee that is not empty and not in a global: {}\n",
                uncovered.join(", ")
            );
        }
        if !below_more.is_empty() && !self.args.common_args.quiet {
            println!(
                "** GATED: the harness relies on footprint stubs of instantiations whose proof \
                 has an execution that keeps two or more new borrows below one reference the \
                 function created, which the stub soundness proof does not cover: {}\n",
                below_more.join(", ")
            );
        }
        self.gen_and_add_concrete_playback(project, harness, &mut result)?;
        Ok(result)
    }

    /// Why the footprint proofs of this run do not show what the ungated mode needs, if they do
    /// not: an option that turns a check off, assumes panics away, drops executions or
    /// properties, or that the ungated mode does not know to keep all of them. The options are an
    /// allowlist by construction: every field of the arguments is named below, so a new option
    /// cannot be added without deciding here whether it keeps every check and every execution;
    /// unstable features and CBMC arguments are allowlists too. The Kani compiler options that
    /// the compiler of `project` ran with must be exactly those that Kani passed it.
    fn footprint_run_weakened(&self, project: &Project) -> Option<String> {
        let crate::args::VerificationArgs {
            c_lib,
            cbmc_args,
            concrete_playback: _,
            coverage,
            default_unwind: _,
            export_json: _,
            exact: _,
            extra_pointer_checks: _,
            fail_fast: _,
            force_build: _,
            gen_c: _,
            harnesses: _,
            harness_timeout: _,
            ignore_global_asm,
            no_assert_overrides: _,
            jobs: _,
            keep_temps: _,
            no_assert_contracts,
            no_assertion_reach_checks: _,
            no_codegen: _,
            no_restrict_vtable: _,
            no_slice_formula: _,
            only_codegen: _,
            only_instrument: _,
            output_format: _,
            output_into_files: _,
            log_file: _,
            print_llbc: _,
            prove_safety_only,
            randomize_layout: _,
            restrict_vtable: _,
            run_sanity_checks: _,
            sarif: _,
            solver: _,
            synthesize_loop_contracts,
            target_dir: _,
            tests: _,
            unwind: _,
            write_json_symtab: _,
            checks,
            common_args,
            cargo: _,
            target: _,
        } = &self.args;
        let crate::args::CheckArgs {
            no_default_checks,
            no_memory_safety_checks,
            no_overflow_checks,
            no_undefined_function_checks,
            no_unwinding_checks,
        } = checks;
        if *no_default_checks
            || *no_memory_safety_checks
            || *no_overflow_checks
            || *no_undefined_function_checks
        {
            let flag = [
                (*no_default_checks, "--no-default-checks"),
                (*no_memory_safety_checks, "--no-memory-safety-checks"),
                (*no_overflow_checks, "--no-overflow-checks"),
                (*no_undefined_function_checks, "--no-undefined-function-checks"),
            ]
            .into_iter()
            .find_map(|(set, flag)| set.then_some(flag))
            .unwrap_or_default();
            return Some(format!("this run turned off checks (`{flag}`)"));
        }
        if *no_unwinding_checks {
            return Some(
                "this run turned off unwinding checks (`--no-unwinding-checks`), which bounds the \
                 proofs silently"
                    .to_string(),
            );
        }
        if *prove_safety_only {
            return Some(
                "this run assumes that panics do not happen (`--prove-safety-only`)".to_string(),
            );
        }
        if !c_lib.is_empty() || *coverage || *ignore_global_asm || *no_assert_contracts {
            let flag = [
                (!c_lib.is_empty(), "--c-lib"),
                (*coverage, "--coverage"),
                (*ignore_global_asm, "--ignore-global-asm"),
                (*no_assert_contracts, "--no-assert-contracts"),
            ]
            .into_iter()
            .find_map(|(set, flag)| set.then_some(flag))
            .unwrap_or_default();
            return Some(format!("this run uses an option that drops code or checks (`{flag}`)"));
        }
        if *synthesize_loop_contracts {
            return Some(
                "this run synthesizes loop contracts (`--synthesize-loop-contracts`)".to_string(),
            );
        }
        let crate::args::common::CommonArgs {
            debug: _,
            quiet: _,
            verbose: _,
            enable_unstable: _,
            dry_run: _,
            unstable_features,
        } = common_args;
        if let Some(feature) =
            unstable_features.iter().find(|feature| !footprint_feature_keeps_checks(**feature))
        {
            return Some(format!(
                "this run enables an unstable feature the ungated mode does not know to keep every \
                 check (`-Z {}`)",
                feature.as_ref()
            ));
        }
        if let Some(arg) = cbmc_arg_outside_allowlist(cbmc_args) {
            return Some(format!(
                "this run passes the CBMC argument `{arg}`, outside those that keep every check and \
                 every execution"
            ));
        }
        // Whatever passed them (`RUSTFLAGS`, cargo's configuration), the compiler records every
        // Kani compiler option it ran with: any difference from those Kani passed keeps the
        // stubs gated, so that no compiler option needs a decision here. So does any variable of
        // its environment that it read and that can change the code it builds.
        project.metadata.iter().find_map(|md| {
            kani_compiler_args_difference(
                &md.kani_compiler_args,
                &project.passed_kani_compiler_args,
            )
            .or_else(|| kani_compiler_env_difference(&md.kani_compiler_env))
        })
    }

    /// Instrument the model `binary` of `harness` for CBMC, in place.
    fn prepare_model(
        &self,
        binary: &Path,
        project: &Project,
        harness: &HarnessMetadata,
    ) -> Result<()> {
        self.instrument_model(binary, binary, project, harness)?;
        if self.args.synthesize_loop_contracts {
            self.synthesize_loop_contracts(binary, binary, harness)?;
        }
        Ok(())
    }

    /// Announce the verification of `harness`, with the stubs it applies.
    fn print_harness_header(&self, harness: &HarnessMetadata, thread_index: usize) {
        if !self.args.common_args.quiet {
            // If the harness is automatically generated, pretty_name refers to the function under verification.
            let mut msg = if harness.is_automatically_generated {
                let inputs = autoharness_inputs_description(harness);
                if matches!(harness.attributes.kind, HarnessKind::Proof) {
                    format!(
                        "Autoharness: Checking function {} against {inputs}...",
                        harness.pretty_name
                    )
                } else {
                    format!(
                        "Autoharness: Checking function {}'s contract against {inputs}...",
                        harness.pretty_name
                    )
                }
            } else {
                format!("Checking harness {}...", harness.pretty_name)
            };

            if rayon::current_num_threads() > 1 {
                msg = format!("Thread {thread_index}: {msg}");
            }

            self.emit_line(&msg);

            // Print stubs applied to this harness so users know which
            // assumptions are in effect.
            let multi = rayon::current_num_threads() > 1;
            let print_line = |line: String| {
                if multi {
                    self.emit_line(&format!("Thread {thread_index}: {line}"));
                } else {
                    self.emit_line(&line);
                }
            };
            for stub in &harness.attributes.stubs {
                print_line(format!("  - Stub: {} -> {}", stub.original, stub.replacement));
            }
            for verified in &harness.attributes.verified_stubs {
                print_line(format!("  - Verified stub: {verified}"));
            }
        }
    }

    /// Prints a summary report of the verification results.
    pub(crate) fn print_final_summary(&self, results: &[HarnessResult<'_>]) -> Result<()> {
        let (automatic, manual): (Vec<_>, Vec<_>) =
            results.iter().partition(|r| r.harness.is_automatically_generated);

        let (successes, failures): (Vec<_>, Vec<_>) =
            manual.into_iter().partition(|r| r.result.status == VerificationStatus::Success);

        let succeeding = successes.len();
        let failing = failures.len();
        let total = succeeding + failing;

        if self.args.concrete_playback.is_some() {
            if failures.is_empty() {
                println!(
                    "INFO: The concrete playback feature never generated unit tests because there were no failing harnesses."
                )
            } else if failures.iter().all(|r| !r.result.generated_concrete_test) {
                eprintln!(
                    "The concrete playback feature did not generate unit tests, but there were failing harnesses. Please file a bug report at {BUG_REPORT_URL}"
                )
            }
        }

        println!("Manual Harness Summary:");

        for failure in failures.iter() {
            println!("Verification failed for - {}", failure.harness.pretty_name);
        }

        if total > 0 {
            println!(
                "Complete - {succeeding} successfully verified harnesses, {failing} failures, {total} total."
            );
        } else {
            match self.args.harnesses.as_slice() {
                [] =>
                // TODO: This could use a better message, possibly with links to Kani documentation.
                // New users may encounter this and could use a pointer to how to write proof harnesses.
                {
                    println!("{NO_HARNESSES_FOUND}")
                }
                // `determine_targets` fails a zero-match filter before codegen, so this arm
                // only guards paths that skip harness filtering.
                _ => return Err(crate::metadata::no_harness_match_error(&self.args.harnesses)),
            };
        }

        if self.args.coverage {
            self.show_coverage_summary()?;
        }

        if self.autoharness_compiler_flags.is_some() {
            self.print_autoharness_summary(automatic);
        }

        Ok(())
    }

    /// Exits the process with an error code if any harness failed.
    ///
    /// Note: Takes `self` "by ownership". This function wants to be able to drop before
    /// exiting with an error code, if needed.
    pub(crate) fn conclude(self, results: &[HarnessResult<'_>]) -> Result<()> {
        // `--quiet` skips `print_final_summary`, so its zero-match error is raised here too.
        if !self.args.harnesses.is_empty()
            && results.iter().all(|r| r.harness.is_automatically_generated)
        {
            return Err(crate::metadata::no_harness_match_error(&self.args.harnesses));
        }

        let failing =
            results.iter().filter(|r| r.result.status != VerificationStatus::Success).count();

        if failing > 0 {
            // Failure exit code without additional error message
            drop(self);
            std::process::exit(1);
        }

        Ok(())
    }

    /// Show a coverage summary.
    ///
    /// This is just a placeholder for now.
    fn show_coverage_summary(&self) -> Result<()> {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Completed, autoharness_inputs_description, cbmc_arg_outside_allowlist, in_input_order,
        kani_compiler_args_difference, kani_compiler_env_difference, prefix_thread_lines,
        run_until_abort,
    };
    use crate::metadata::tests::mock_proof_harness;
    use anyhow::{Result, anyhow};
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::time::Duration;

    /// Only a harness without caveats may claim to check "all possible inputs" unqualified;
    /// an `Rc`/`Arc` harness is qualified even though it is not `is_bounded` (#4752).
    #[test]
    fn autoharness_inputs_description_qualifies_every_caveat() {
        let mut h = mock_proof_harness("f", None, None, None);
        assert_eq!(autoharness_inputs_description(&h), "all possible inputs");
        h.has_refcount_caveat = true;
        assert_eq!(
            autoharness_inputs_description(&h),
            "all possible inputs (with finitely modeled Rc/Arc reference counts)"
        );
        h.is_bounded = true;
        let both = autoharness_inputs_description(&h);
        assert!(both.contains("bounded for some arguments") && both.contains("Rc/Arc"), "{both}");
        h.has_refcount_caveat = false;
        assert_eq!(
            autoharness_inputs_description(&h),
            "all possible inputs (bounded for some arguments)"
        );
    }

    #[test]
    fn thread_prefixes_preserve_trailing_newlines() {
        for (output, expected) in [
            ("", ""),
            ("result", "Thread 2: result"),
            ("result\n", "Thread 2: result\n"),
            ("\nresult\n", "Thread 2: \nThread 2: result\n"),
            ("result\n\n", "Thread 2: result\nThread 2: \n"),
        ] {
            assert_eq!(prefix_thread_lines(output, 2), expected);
        }
    }

    /// What one unit of work should do when it runs.
    #[derive(Clone, Copy)]
    enum Unit {
        Pass,
        /// Completes, and latches the abort.
        Abort,
        /// Fails for a reason of its own, unrelated to `--fail-fast`.
        Error,
    }

    /// Run `units` on a single thread, so the order they are visited in is the order given.
    fn run_sequential(units: &[Unit]) -> (Result<(Vec<usize>, bool)>, Vec<usize>) {
        run_on(units, 1)
    }

    fn run_on(units: &[Unit], threads: usize) -> (Result<(Vec<usize>, bool)>, Vec<usize>) {
        let ran: Mutex<Vec<usize>> = Mutex::new(Vec::new());
        let indexed: Vec<(usize, Unit)> = units.iter().copied().enumerate().collect();
        let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();

        let outcome = pool.install(|| {
            run_until_abort(&indexed, |(idx, unit)| {
                ran.lock().unwrap().push(*idx);
                match unit {
                    Unit::Pass => Ok(Completed { payload: *idx, aborts: false }),
                    Unit::Abort => Ok(Completed { payload: *idx, aborts: true }),
                    Unit::Error => Err(anyhow!("unit {idx} failed for its own reasons")),
                }
            })
        });

        let mut ran = ran.into_inner().unwrap();
        ran.sort_unstable();
        (outcome, ran)
    }

    /// The property the whole design rests on: an abort is reported through the returned flag and
    /// never through the `Err` channel.
    ///
    /// This is what makes it impossible for an abort to displace a genuine error. `try_for_each`
    /// surfaces only one `Err`, so as long as an abort never produces one, whatever `Err` comes
    /// back is a real failure. Revert the latch to an `Err(FailFastAbort)` and this test fails.
    #[test]
    fn an_abort_is_not_reported_as_an_error() {
        let (outcome, _) = run_sequential(&[Unit::Abort]);
        let (payloads, aborted) = outcome.expect("an abort must not surface as an error");
        assert!(aborted, "the abort must be reported through the flag");
        assert_eq!(payloads, vec![0], "the aborting unit's own payload is kept");
    }

    /// The reviewer's scenario: one unit trips the abort while another returns a genuine error, both
    /// in flight at once. The genuine error must be what propagates.
    ///
    /// Both units wait for the other to start, so on a pool that runs them in parallel the abort
    /// and the error really do overlap. The wait is bounded, so nothing hangs.
    ///
    /// Rayon is free not to split a two-element iterator, and if it serializes them the aborting
    /// unit would latch the abort before the erroring unit ran, leaving no genuine error to
    /// displace and no way to assert one. So the aborting unit latches the abort only once it has
    /// seen the other unit start. Serialized, it declines to abort and the erroring unit runs
    /// afterwards, so the assertion holds either way rather than failing on a scheduling accident.
    #[test]
    fn a_genuine_error_is_not_displaced_by_a_concurrent_abort() {
        let started = AtomicUsize::new(0);
        let units = [Unit::Abort, Unit::Error];
        let indexed: Vec<(usize, Unit)> = units.iter().copied().enumerate().collect();
        let pool = rayon::ThreadPoolBuilder::new().num_threads(2).build().unwrap();

        let outcome = pool.install(|| {
            run_until_abort(&indexed, |(idx, unit)| {
                started.fetch_add(1, Ordering::SeqCst);
                let mut both_in_flight = false;
                for _ in 0..1_000 {
                    if started.load(Ordering::SeqCst) >= 2 {
                        both_in_flight = true;
                        break;
                    }
                    std::thread::sleep(Duration::from_millis(1));
                }
                match unit {
                    Unit::Abort => Ok(Completed { payload: *idx, aborts: both_in_flight }),
                    _ => Err(anyhow!("unit {idx} failed for its own reasons")),
                }
            })
        });

        let err = outcome.expect_err("the genuine error must propagate");
        assert_eq!(err.to_string(), "unit 1 failed for its own reasons");
    }

    /// A slow unit must not hold back the units queued after it while other workers are idle.
    ///
    /// Rayon's default splitter divides a slice only about `log2(threads)` times before folding
    /// the rest of a chunk sequentially on one worker. On a three-thread pool that turns twelve
    /// units into four chunks of three, so unit 1 would be queued behind unit 0 on the same
    /// worker and could not start until unit 0 finished, even with two workers idle. Unit 0 waits
    /// (bounded, so nothing hangs) for unit 1 to start; without `with_max_len(1)` the wait times
    /// out, since unit 1 cannot start before unit 0 returns.
    #[test]
    fn a_slow_unit_does_not_hold_back_the_units_after_it() {
        let unit_1_started = AtomicBool::new(false);
        let units = [Unit::Pass; 12];
        let indexed: Vec<(usize, Unit)> = units.iter().copied().enumerate().collect();
        let pool = rayon::ThreadPoolBuilder::new().num_threads(3).build().unwrap();

        let outcome = pool.install(|| {
            run_until_abort(&indexed, |(idx, _)| {
                let saw_unit_1_start = match *idx {
                    0 => {
                        let mut seen = false;
                        for _ in 0..5_000 {
                            if unit_1_started.load(Ordering::SeqCst) {
                                seen = true;
                                break;
                            }
                            std::thread::sleep(Duration::from_millis(1));
                        }
                        seen
                    }
                    1 => {
                        unit_1_started.store(true, Ordering::SeqCst);
                        true
                    }
                    _ => true,
                };
                Ok(Completed { payload: saw_unit_1_start, aborts: false })
            })
        });

        let (payloads, aborted) = outcome.expect("a clean run must succeed");
        assert!(!aborted);
        assert_eq!(payloads.len(), 12);
        assert!(payloads[0], "unit 1 must start on another worker while unit 0 is still running");
    }

    /// A genuine error propagates when nothing aborts, which is the behaviour that existed before
    /// `--fail-fast` and must not regress.
    #[test]
    fn a_genuine_error_propagates_on_its_own() {
        let (outcome, _) = run_sequential(&[Unit::Pass, Unit::Error]);
        let err = outcome.expect_err("a genuine error must propagate");
        assert_eq!(err.to_string(), "unit 1 failed for its own reasons");
    }

    /// An abort stops units that have not started. The unit after it never runs, which is why the
    /// error it would have raised is absent rather than swallowed.
    #[test]
    fn an_abort_stops_units_that_have_not_started() {
        let (outcome, ran) = run_sequential(&[Unit::Abort, Unit::Error]);
        let (payloads, aborted) = outcome.expect("the skipped unit never ran, so no error exists");
        assert!(aborted);
        assert_eq!(payloads, vec![0]);
        assert_eq!(ran, vec![0], "the unit after the abort must not have run");
    }

    /// Units that completed before the abort keep their payloads, in input order rather than
    /// completion order. This is the original defect the branch fixes.
    #[test]
    fn units_completed_before_an_abort_are_kept_in_order() {
        let (outcome, _) = run_sequential(&[Unit::Pass, Unit::Pass, Unit::Abort, Unit::Pass]);
        let (payloads, aborted) = outcome.expect("an abort is not an error");
        assert!(aborted);
        assert_eq!(payloads, vec![0, 1, 2], "completed payloads kept, in input order");
    }

    /// The ordering step, on an input it can actually fail on.
    ///
    /// The runs above are all on a one-thread pool, where units complete in index order and the
    /// sort is a no-op: delete it and every one of them still passes. Under `--jobs N` completion
    /// order really is shuffled, so drive the sort directly with a shuffled input.
    #[test]
    fn payloads_are_restored_to_input_order() {
        let shuffled = vec![(3, "d"), (0, "a"), (2, "c"), (1, "b")];
        assert_eq!(in_input_order(shuffled), vec!["a", "b", "c", "d"]);
    }

    /// Already-ordered and empty inputs are the boundary cases.
    #[test]
    fn in_input_order_handles_sorted_and_empty_inputs() {
        assert_eq!(in_input_order(vec![(0, "a"), (1, "b")]), vec!["a", "b"]);
        assert!(in_input_order(Vec::<(usize, &str)>::new()).is_empty());
    }

    /// A run where nothing aborts and nothing fails reports no abort and keeps everything.
    #[test]
    fn a_clean_run_reports_no_abort() {
        let (outcome, _) = run_sequential(&[Unit::Pass, Unit::Pass, Unit::Pass]);
        let (payloads, aborted) = outcome.expect("a clean run must succeed");
        assert!(!aborted);
        assert_eq!(payloads, vec![0, 1, 2]);
    }

    fn strings(args: &[&str]) -> Vec<String> {
        args.iter().map(|arg| arg.to_string()).collect()
    }

    /// The ungated mode compares the Kani compiler options the compiler ran with and those Kani
    /// passed as multisets: the order may differ, an extra option, a missing one or a repeated
    /// one may not, and the first difference is named.
    #[test]
    fn kani_compiler_args_compare_as_multisets() {
        let passed =
            strings(&["--check-version=1", "--reachability=harnesses", "--log-level=warn"]);
        let reordered =
            strings(&["--reachability=harnesses", "--log-level=warn", "--check-version=1"]);
        assert_eq!(kani_compiler_args_difference(&passed, &passed), None);
        assert_eq!(kani_compiler_args_difference(&reordered, &passed), None);
        let mut extra = passed.clone();
        extra.insert(1, "--ignore-global-asm".to_string());
        let reason = kani_compiler_args_difference(&extra, &passed).unwrap();
        assert!(
            reason.contains("`--ignore-global-asm`, which Kani did not pass itself"),
            "{reason}"
        );
        let mut repeated = passed.clone();
        repeated.push("--log-level=warn".to_string());
        let reason = kani_compiler_args_difference(&repeated, &passed).unwrap();
        assert!(reason.contains("`--log-level=warn`, which Kani did not pass itself"), "{reason}");
        let missing = strings(&["--check-version=1", "--log-level=warn"]);
        let reason = kani_compiler_args_difference(&missing, &passed).unwrap();
        assert!(
            reason.contains("ran without the Kani compiler option `--reachability=harnesses`"),
            "{reason}"
        );
        let reason = kani_compiler_args_difference(&[], &passed).unwrap();
        assert!(reason.contains("`--check-version=1`, which Kani passes"), "{reason}");
    }

    /// The ungated mode accepts the environment variables that cannot change the code that the
    /// compiler builds, with any value, and no other.
    #[test]
    fn kani_compiler_env_accepts_only_variables_without_codegen() {
        let env = |pairs: &[(&str, &str)]| -> std::collections::BTreeMap<String, String> {
            pairs.iter().map(|(name, value)| (name.to_string(), value.to_string())).collect()
        };
        assert_eq!(kani_compiler_env_difference(&env(&[])), None);
        assert_eq!(
            kani_compiler_env_difference(&env(&[
                ("KANI_LOG", "kani_driver=debug"),
                ("CACHE_STATS", "1"),
                ("KANI_REACH_DEBUG", ""),
                ("GLIBC_TUNABLES", "glibc.malloc.hugetlb=0"),
            ])),
            None
        );
        let reason = kani_compiler_env_difference(&env(&[
            ("GLIBC_TUNABLES", "glibc.malloc.hugetlb=1"),
            ("KANI_ALIASING_EXPOSE_SLOTS", "2"),
        ]))
        .unwrap();
        assert!(reason.contains("`KANI_ALIASING_EXPOSE_SLOTS`"), "{reason}");
        assert!(reason.contains("`--force-build`"), "{reason}");
    }

    /// The first CBMC argument outside the allowlist is named, as CBMC reads it: with one dash or
    /// two, a value after `=` or as the next argument, and an option whose value is missing.
    #[test]
    fn cbmc_args_name_the_first_outside_the_allowlist() {
        let args = |args: &[&str]| -> Vec<std::ffi::OsString> {
            args.iter().map(std::ffi::OsString::from).collect()
        };
        assert_eq!(cbmc_arg_outside_allowlist(&args(&[])), None);
        assert_eq!(
            cbmc_arg_outside_allowlist(&args(&["--object-bits", "12", "-z3", "--unwind=3"])),
            None
        );
        assert_eq!(
            cbmc_arg_outside_allowlist(&args(&[
                "--object-bits",
                "12",
                "--no-unwinding-assertions"
            ])),
            Some("--no-unwinding-assertions".to_string())
        );
        assert_eq!(
            cbmc_arg_outside_allowlist(&args(&["-no-pointer-check", "--depth", "10"])),
            Some("-no-pointer-check".to_string())
        );
        assert_eq!(
            cbmc_arg_outside_allowlist(&args(&["--trace=yes"])),
            Some("--trace=yes".to_string())
        );
        assert_eq!(cbmc_arg_outside_allowlist(&args(&["--unwind"])), Some("--unwind".to_string()));
        assert_eq!(cbmc_arg_outside_allowlist(&args(&["file.c"])), Some("file.c".to_string()));
    }
}
