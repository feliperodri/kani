#!/usr/bin/env python3
"""Check, on the source, the sites of the footprint items that the ungated mode lifts: keeps, frees of a `Box`, and
statics as sources (the script-based test `aliasing_item_kind_sites` runs this).

usage: check_item_kind_sites.py <kani repository root>

The stub theorems for keeps (`theorem_stub_sound_k`, `theorem_stub_sound_s` for `same(ret...)`),
for frees (`theorem_stub_sound_d`) and for static items (`theorem_stub_sound_r`,
`theorem_stub_sound_k_r`) rest on code that no proof reads: the macros that emit the keeps'
sources, records and stubs, the frees' saves and drops, and the statics' bindings; the
compiler's lowering of the footprint hooks; and the library functions that keep the records.
The ungated mode lifts the gate of those items only while these obligations hold. This script
pins the sites their hypotheses name, so that a plausible edit fails it:
  1. The macros' walks: every `match` over footprint items (`FpItem`), keep kinds (`Kept`) and
     source roots (`SrcRoot`) lists the variants, without a wildcard or binding arm; every
     `if let FpItem::` is a condition's walk into both branches; `keep_src` and `keep_kind` give
     each kind of keep its source and its kind; the exclusion list sets its bit for every keep,
     `same(...)` keep, `frees` item and `static` item, and the gate's mark carries them.
  2. Keep sources: the proof records the source of every keep that has one, in the condition tree
     of the items (the saved conditions), after its start (mark 0) and before its simulation and
     mark 1; the stub's keep reads the same holder (`src_holder`), whose field holders the
     prepass computes before the stub's havoc; the lowering of the three keep hooks fails closed
     where it cannot find a pointer (`fp_pointer`: one path, no enum, no constant) or where the
     keep's numbers are not constants, and returns no empty action list.
  3. Keep kinds: a `same(ret...)` keep names another `returns` keep that is not one itself, or the
     macro fails; the stub's keeps run in the stub's tail, between its marks, others first and
     `same(ret...)` last, each where the kept address is not null, and the tail stays last; the
     lowering stores the keep's tag at the kept place (the escape bit sees it in the ungated
     mode); the stub's dispatch gives the unknown tag to a kind the macros do not make, and the
     proof's check fails for one.
  4. Declared nodes: `fp_keep_node` alone computes them, for the proof and the stub, in one `if`
     chain; the `where` clauses go to the proof's record only with `stub` false and to the stub's
     only with `stub` true, the first covering clause first.
  5. The proof's keep records: each field is written only by its function, each of which returns
     in specification mode and outside the proof's top-level call; the proof's start clears the
     fields the check tests first, and the proof records the kept pointers after the body,
     before the keeps' check (mark 8) and its end check (mark 2).
  6. Frees: only an argument's `Box`; the stub saves each freed argument before its gate, drops
     the saved copy, forgets every other argument, and replays the deallocation through the
     source's holder; the compiler accepts only a `Box` of the global allocator whose pointee is
     sized and needs no drop; the stub's deallocation event goes to the deallocation's verdict,
     the simulation's checks the strong protectors; the deallocations of the instrumentation are
     those of `__rust_dealloc` and `__rust_realloc`, whose wrapper decides a deallocation in a
     proof of memory that existed at the call as undecided unless a `frees` item's replay covers
     it; the proof's write set adds a `frees` target for exactly the freed arguments, and the code
     generation of the contract turns exactly those into frees targets.
  7. Statics: a `static` item's source is a raw pointer to the static, held in a local the macro
     binds outside specification mode (in the proof after mark 0, in the stub after its
     preconditions), flagged as a static, which the placement check never counts as a protected
     argument; the tag of a constant pointer is the root tag and that of a thread-local's address
     the unknown tag; the placement count takes the call's arguments only.
  8. The proof's statics: every contract harness is instrumented with goto-instrument's `--dfcc`,
     which makes every static nondeterministic at the harness's start, except the aliasing checks'
     own state (`--nondet-static-exclude`, by marker) and the constants, which are exactly the
     immutable statics without interior mutability. In the ungated mode, the proof's top-level
     call (`watched_fp_enter`) gives every static the program may write any value again, after
     everything the harness ran and before the stored bits are forgotten (so their pointers have
     no known tag): one call, nowhere else, of a function the compiler generates from the symbol
     table once the harness is codegened, over every variable of static lifetime, thread-locals
     and `extern` statics included, that is not a constant, a verifier symbol (`__CPROVER`) or the
     state of Kani's checks (by marker, never by name); a static it cannot write fails as
     unsupported; and it reaches a cover without which the driver's record counts no proof.
  9. The keeps' bound and the exclusions that stay: the count of kept new borrows below a `W` the
     body filled grows only where the verdict says so, for new borrows; the proof's return covers
     an execution with two or more of them, whatever `W`'s permission, and the driver's record
     counts an instantiation only where that cover is never satisfied; the keeps' end still fails
     closed for two below a Reserved interior-mutable `W`; a loop head fails closed in the ungated
     mode after a stub (not inside a proof), and the stub of a footprint whose function may recurse
     stays gated (a loop with a contract keeps the stub gated only with lifted items: rule 210).
  201. Static sources and the extent check: an item's flags say whether its source is a static
     (bit 0, nothing else); the stub's extent check counts the range of every other item, and for a
     static source only checks that the range lies inside the static (the proof runs on the
     caller's own static, the same allocation in both), the check before the early return.
  202. The release of a `frees` argument, the havoc of a `stores` place (`write_any_raw`, only in
     the replacement, where the macros wrote it), and the clause walk: at the stub's replacement itself, the
     walk skips a call that the contract macros wrote of `core::mem::drop` of a `Box` of the global
     allocator whose pointee is sized and needs no drop (the stub's release of the saved `Box`, the
     deallocation the footprint declares), and nothing else; that drop ends in Kani's C model of
     `__rust_dealloc`, whose only assumptions follow the assertions of the same conditions.
  203. The bytes of the havoc of the statics (every byte pattern): the havoc's set is
     the filtered symbol table, whole; each static gets a nondeterministic value of its own type,
     the whole object (every bit pattern: the goto program's nondeterministic values are any bits
     of their type, padding included), with nothing between the havoc and its cover that could
     constrain the new bytes.
  205. Statics under the verifier's names: a static that the program, not Kani, exports under a
     name the verifier reserves (`__CPROVER`, which the havoc's filter and DFCC's leave out) fails
     the proof closed, each one, from the havoc of the statics. What tells the program's statics
     from Kani's (`kani_defined` and the expansion tests) is pinned whole by rule 206, and so are
     the places that make a static's symbol; the record of those symbols is written and read only
     where it is today, over the whole compiler.
  204. The keeps' bound's message: an instantiation whose proof would cover the call but for the
     keeps' bound is still uncovered (or ungenerated) for the verdict, and only its message is its
     own, chosen after the verdict.
  206. Whole pins: the short library and lowering functions the hypotheses of their stub theorems rest on (the
     keeps' records and checks, the stub's event and the proof's replay of an item, the havoc of
     the statics and the exclusion of the checks' state, the nested static allocations, interior
     mutability, the exclusion list, its mark and its message, the extraction and the lowering of
     the marks, and the notion of Kani's own definitions), with their footprint-specific callees,
     are pinned whole: a hash of each item from its first attribute to its closing brace, without
     comments, so that an early return, a changed value, an ignored result or a changed signature
     fails. Each is found by a parse, as the one definition of its name (a raw identifier counts
     as its name), or as the one occurrence of its head; their files have no `cfg` attribute but
     the known ones and no raw function names, and each pinned model's marker names one item of
     the library. `--print-pins` prints the hashes after a reviewed change.
  207. The gate's message names every kind of footprint item the exclusion list may hold, from its
     one table of names.
  208. The combinations, an allowlist: a footprint with items of one class (static sources,
     `frees` items, keeps of any kind) leaves the exclusion list, and so do the two pairs a theorem
     covers (a static source with keeps none of which is `same(ret...)`, `theorem_stub_sound_k_r`;
     a static source with `frees` items, `theorem_stub_sound_d_r`); every other footprint with
     items of two classes or more stays on it, with every kind it has as the reasons, and the
     gate's message names them as one combination. The bits and the marks are each defined once,
     in code; the stub ends with its footprint's gate mark, and only the extraction of the marks
     builds an `Action::FpMark` (the places that consume the mark are pinned whole by rule 206).
  210. The lifted items with loops, `kani::alias` predicates and recursion: a stub with items of
     the lifted classes (static sources, `frees` items, keeps of any kind, by the actions of its
     body) keeps its gate, by a check of its own, where its function, or a function it may call,
     may run a loop with a contract, call a `kani::alias` predicate (in a loop's invariant too),
     call itself, or make a call that the scan cannot follow; the finder, the kinds, the
     combination and its message are pinned whole by rule 206, and so is the check in the lowering
     of the marks. The constants and names, the values the kinds match (the library's unit of a
     `frees` item, the macros' keep kinds), the stub's two fields (each set once, the kinds before
     the insertion of the body's actions), and the uses of the four functions are pinned here. The
     rule does not depend on the exclusion of loops (rule 9), which a footprint without lifted items
     may lose.
  211. Every stub of a function that, or a function it may call, makes a call that the checks
     cannot follow (`FP_COMBINED_UNKNOWN` of the finder of rule 210: a call through a function
     pointer, also in the shims of `<fn(..) as Fn*>`, a `dyn` method or the drop of a trait object,
     an explicit tail call, a callee that does not resolve, more bodies than the scan reads) counts
     as a stub of a function that may call itself (`FpStub::owner_recursive`, through
     `fp_call_unresolved`, pinned whole), and the gate's message for recursion names such calls:
     the search for recursion adds no edge for them, and no proof's harness can make a call through
     a function pointer that a caller passes.
  212. A value that holds a function pointer (`holds_fn_pointer`, pinned whole) is one that the
     gate cannot check (`value_check`, which `check_count_sites.py` pins whole): no harness can
     generate a function pointer, so no proof covers the ones that a caller passes.
  209. The files the checks read are the ones the compiler builds: no `#[path]`, no `include!`, no
     `cfg_attr` that gives an item a path or a `cfg`, no nested block comment in the compiler's,
     the driver's and the libraries' sources, and in the monitor Verus proves `verus_keep_ghost`
     only inside `cfg_attr` or on its ghost code; the provenance check of Kani's attributes is called from one place;
     the macros define one `mark`.
Exit status 0 when every check holds."""
import functools, hashlib, json, os, re, sys

PRINT_PINS = '--print-pins' in sys.argv

# Rule 206's whole pins: (file, unit) -> the first 16 hex digits of the SHA-256 of its body without
# comments, whitespace normalized (`whole_units`).
WHOLE_PINS = {
    ('library/kani_core/src/aliasing_footprint.rs', 'watched_fp_keeps_end'): '7939facbb6e24f0a',
    ('library/kani_core/src/aliasing_footprint.rs', 'watched_fp_keep_check'): '53063cb77367508b',
    ('library/kani_core/src/aliasing_footprint.rs', 'watched_fp_kept'): 'a5ffc80ecfe47e21',
    ('library/kani_core/src/aliasing_footprint.rs', 'watched_fp_keep_src'): '799676bd9487726b',
    ('library/kani_core/src/aliasing_footprint.rs', 'watched_fp_keeps_begin'): '03f3115f3f6be92e',
    ('library/kani_core/src/aliasing_footprint.rs', 'watched_fp_keep'): '3b1cc3601dcff1b6',
    ('library/kani_core/src/aliasing_footprint.rs', 'watched_fp_keep_where'): '9b17e0cd01af5d71',
    ('library/kani_core/src/aliasing_footprint.rs', 'watched_fp_keeps_done'): '7b46624409e69485',
    ('library/kani_core/src/aliasing_footprint.rs', 'watched_fp_event'): 'd835a012f7b108be',
    ('library/kani_core/src/aliasing_footprint.rs', 'watched_fp_sim'): '8e3708cd7ff1a0b4',
    ('library/kani_core/src/aliasing_footprint.rs', 'watched_fp_kept_below_one'): '6e306914623f818b',
    ('library/kani_core/src/aliasing_footprint.rs', 'fp_keep_node'): '402071d43d1698d5',
    ('library/kani_core/src/aliasing_footprint.rs', 'fp_keep_new'): '3a612de6985f8380',
    ('library/kani_core/src/aliasing_footprint.rs', 'fp_range'): '4971e3900e1823e3',
    ('library/kani_core/src/aliasing_footprint.rs', 'fp_range_in'): 'e74431a42642633f',
    ('library/kani_core/src/aliasing_footprint.rs', 'fp_after_call_event'): '77af11536c9f971c',
    ('library/kani_core/src/aliasing_footprint.rs', 'fp_is_ub'): '19a8889022356d83',
    ('library/kani_core/src/aliasing_footprint.rs', 'fp_is_unknown'): 'c76e9d492785d1e8',
    ('library/kani_core/src/aliasing_footprint.rs', 'fp_x_note'): 'dce0456701c4996a',
    ('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs', 'checks_state_statics'): '5686fc6ea682f372',
    ('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs', 'codegen_havoc_statics_fn'): '298b4715d3c62d0f',
    ('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs', 'reserved_name_statics'): '40530ca4036335ca',
    ('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs', 'havoc_writable'): '805f922de6c233a9',
    ('kani-compiler/src/codegen_cprover_gotoc/codegen/operand.rs', 'codegen_nested_static_allocation'): '24d50c8adb8e0bd4',
    ('kani-compiler/src/codegen_cprover_gotoc/codegen/operand.rs', 'codegen_instance_pointer'): 'd7efe5dbe9cee9b2',
    ('kani-compiler/src/codegen_cprover_gotoc/codegen/operand.rs', 'codegen_static_pointer'): '0c08e301a673055f',
    ('kani-compiler/src/codegen_cprover_gotoc/codegen/operand.rs', 'codegen_thread_local_pointer'): '000b80eb8613c405',
    ('library/kani_macros/src/sysroot/contracts/footprint.rs', 'ungated_exclusions'): 'e4d3f65e3540e7ba',
    ('library/kani_macros/src/sysroot/contracts/footprint.rs', 'gate_mark'): '0068ecc37cedcafd',
    ('library/kani_macros/src/sysroot/contracts/footprint.rs', 'mark'): '408c2b892032e96a',
    ('kani-compiler/src/kani_middle/transform/check_aliasing.rs', 'fp_excluded_gate_msg'): 'a58abb85b1c7301d',
    ('kani-compiler/src/kani_middle/transform/check_aliasing.rs', 'is_frees_release'): '9695b07dd9c91cd1',
    ('kani-compiler/src/kani_middle/attributes.rs', 'kani_defined'): '613467b90c898616',
    ('kani-compiler/src/kani_middle/attributes.rs', 'from_kani_expansion'): '41ed97fd8015cdee',
    ('kani-compiler/src/kani_middle/attributes.rs', 'from_kani_crate_expansion'): 'cb5153cdf3e66925',
    ('kani-compiler/src/kani_middle/attributes.rs', 'is_kani_crate'): '47836b942f774115',
    ('kani-compiler/src/kani_middle/attributes.rs', 'kani_library_dirs'): 'b3bfe1e82795ec55',
    ('kani-compiler/src/kani_middle/attributes.rs', 'check_kanitool_provenance'): '4ae39b8d90228a75',
    ('kani-compiler/src/codegen_cprover_gotoc/codegen/assert.rs', 'codegen_assert_assume_false'): 'f8bf00b32d5ffc58',
    ('kani-compiler/src/codegen_cprover_gotoc/codegen/assert.rs', 'codegen_assert_assume'): 'f1b00095e74f8cb0',
    ('kani-compiler/src/kani_compiler.rs', 'after_analysis'): '70b0828de88b46fa',
    ('library/kani_core/src/aliasing_footprint.rs', 'wfp'): '344def8da78ff46f',
    ('library/kani_core/src/aliasing_footprint.rs', 'wfp_m'): '93e7fe8e8525deff',
    ('library/kani_core/src/aliasing_footprint.rs', 'wfp_calls'): '617f8cfc15ed65dc',
    ('kani-compiler/src/kani_middle/transform/check_aliasing.rs', 'the FootprintMark arm of the action extraction'): '037049b383353831',
    ('kani-compiler/src/kani_middle/transform/check_aliasing.rs', 'the FpMark arm of the lowering'): 'd3d09b7e83275dbc',
    # The combinations of the lifted items (rule 210).
    ('kani-compiler/src/kani_middle/transform/check_aliasing.rs', 'fp_combined_features'): '065cbe30f0b50e37',
    ('kani-compiler/src/kani_middle/transform/check_aliasing.rs', 'fp_lifted_kinds'): '49ba933160a84ce7',
    ('kani-compiler/src/kani_middle/transform/check_aliasing.rs', 'fp_combination'): '1d273e340bfdcfa2',
    ('kani-compiler/src/kani_middle/transform/check_aliasing.rs', 'fp_combined_gate_msg'): '23deae74f418486d',
    ('kani-compiler/src/kani_middle/transform/check_aliasing.rs', 'is_loop_contract_register_fn'): '0d6dc184c48b7c25',
    ('kani-compiler/src/kani_middle/transform/check_aliasing.rs', 'fp_call_unresolved'): '3407f669d618d998',
    ('kani-compiler/src/kani_middle/transform/check_aliasing.rs', 'holds_fn_pointer'): 'b91f4773f1536f7f',
    ('kani-compiler/src/kani_middle/mod.rs', 'impl TyVisitor for FindUnsafeCell'): 'd6b64c52c49baeee',
    ('kani-compiler/src/kani_middle/attributes.rs', 'attributes::fn_marker'): 'd2584bbdccefb7ad',
}

FPM = os.path.join('library', 'kani_macros', 'src', 'sysroot', 'contracts', 'footprint.rs')
CHK = os.path.join('library', 'kani_macros', 'src', 'sysroot', 'contracts', 'check.rs')
REP = os.path.join('library', 'kani_macros', 'src', 'sysroot', 'contracts', 'replace.rs')
CA = os.path.join('kani-compiler', 'src', 'kani_middle', 'transform', 'check_aliasing.rs')
CON = os.path.join('kani-compiler', 'src', 'codegen_cprover_gotoc', 'codegen', 'contract.rs')
HK = os.path.join('kani-compiler', 'src', 'codegen_cprover_gotoc', 'overrides', 'hooks.rs')
CI = os.path.join('kani-compiler', 'src', 'codegen_cprover_gotoc', 'compiler_interface.rs')
OP = os.path.join('kani-compiler', 'src', 'codegen_cprover_gotoc', 'codegen', 'operand.rs')
SV = os.path.join('kani-compiler', 'src', 'codegen_cprover_gotoc', 'codegen', 'static_var.rs')
GI = os.path.join('kani-driver', 'src', 'call_goto_instrument.rs')
RN = os.path.join('kani-driver', 'src', 'harness_runner.rs')
MEM = os.path.join('library', 'kani_core', 'src', 'mem.rs')
FP = os.path.join('library', 'kani_core', 'src', 'aliasing_footprint.rs')
KL = os.path.join('library', 'kani', 'kani_lib.c')
MID = os.path.join('kani-compiler', 'src', 'kani_middle', 'mod.rs')
WA = os.path.join('library', 'kani_core', 'src', 'aliasing_watched.rs')
AT = os.path.join('kani-compiler', 'src', 'kani_middle', 'attributes.rs')
AS = os.path.join('kani-compiler', 'src', 'codegen_cprover_gotoc', 'codegen', 'assert.rs')
KC = os.path.join('kani-compiler', 'src', 'kani_compiler.rs')

# Comments, string literals (plain, byte, raw) and char literals, in source order.
TOKEN = re.compile(r'//[^\n]*|/\*.*?\*/|(?<![A-Za-z0-9_])b?r(?P<h>#*)".*?"(?P=h)|b?"(?:\\.|[^"\\])*"'
                   r"|'(?:\\.|[^\\'\n])'", re.S)
BRACKET = re.compile(r'[()\[\]{}]')


@functools.lru_cache(maxsize=None)
def clean(text):
    """`text` with comments blanked (newlines kept) and char literals made neutral; strings stay."""
    def sub(m):
        t = m.group()
        if t.startswith('//') or t.startswith('/*'):
            return re.sub(r'[^\n]', ' ', t)
        if t.startswith("'"):
            return "'c'" + ' ' * (len(t) - 3)
        return t
    return TOKEN.sub(sub, text)


@functools.lru_cache(maxsize=None)
def blank_strings(text):
    """`text` (cleaned) with the contents of its string literals blanked, indices kept."""
    return TOKEN.sub(lambda m: m.group() if m.group().startswith("'") else
                     re.sub(r'[^\n]', ' ', m.group()), text)


def close_of(text, i, blank=None):
    """The index of the bracket that closes the one at `i` (strings skipped)."""
    blank = blank_strings(text) if blank is None else blank
    depth = 0
    for m in BRACKET.finditer(blank, i):
        if m.group() in '([{':
            depth += 1
        else:
            depth -= 1
            if depth == 0:
                return m.start()
    return len(text) - 1


def string_start(text, i):
    """Whether a string literal starts at `i`."""
    m = TOKEN.match(text, i)
    return bool(m) and not m.group().startswith(("//", "/*", "'"))


def string_end(text, i):
    """The index past the string literal that starts at `i`."""
    return TOKEN.match(text, i).end()


def functions(text):
    """(name, body) of every `fn` with a body in `text` (cleaned), found outside strings."""
    out, blank = [], blank_strings(text)
    for m in re.finditer(r'\bfn\s+([A-Za-z_][A-Za-z0-9_]*)', blank):
        i = blank.find('{', m.end())
        semi = blank.find(';', m.end())
        if i < 0 or (0 <= semi < i):
            continue
        out.append((m.group(1), text[i:close_of(text, i, blank) + 1]))
    return out


def code(body):
    return re.sub(r'\s+', ' ', body).strip()


def in_order(c, parts):
    i = 0
    for p in parts:
        j = c.find(p, i)
        if j < 0:
            return False
        i = j + len(p)
    return True


def fns_of(text):
    out = {}
    for name, body in functions(clean(text)):
        out.setdefault(name, []).append(code(body))
    return out


def one(fns, name, errors, where):
    bodies = fns.get(name, [])
    if len(bodies) != 1:
        errors.append(f'{where}: {len(bodies)} functions named {name}, not one')
        return None
    return bodies[0]


def scan(c, j, end, stop):
    """The index of the first `stop(c, k)` at bracket depth 0 from `j` (strings skipped), or the
    index of a closing bracket at depth 0, or `end`."""
    depth, k = 0, j
    while k < end:
        if c[k] in "\"br" and string_start(c, k):
            k = string_end(c, k)
            continue
        ch = c[k]
        if ch in '([{':
            depth += 1
        elif ch in ')]}':
            if depth == 0:
                return k
            depth -= 1
        elif depth == 0 and stop(c, k):
            return k
        k += 1
    return end


def split_top(s, sep):
    """`s` split at `sep` outside brackets and strings."""
    parts, start = [], 0
    while True:
        k = scan(s, start, len(s), lambda c, k: c.startswith(sep, k))
        if k >= len(s) or not s.startswith(sep, k):
            parts.append(s[start:])
            return [p.strip() for p in parts]
        parts.append(s[start:k])
        start = k + len(sep)


def match_arms(c, i):
    """The arms (pattern, body) of the match block whose `{` is at `i` in the code `c`."""
    arms, end, j = [], close_of(c, i), i + 1
    while j < end:
        while j < end and c[j] in ' ,':
            j += 1
        if j >= end:
            break
        k = scan(c, j, end, lambda c, k: c.startswith('=>', k))
        pattern, k = c[j:k].strip(), k + 2
        while k < end and c[k] == ' ':
            k += 1
        if k < end and c[k] == '{':
            stop = close_of(c, k) + 1
        else:
            stop = scan(c, k, end, lambda c, k: c[k] == ',')
        arms.append((pattern, c[k:stop]))
        j = stop
    return arms


def matches(c):
    """The arms of every `match` in the code `c`."""
    out, blank = [], blank_strings(c)
    for m in re.finditer(r'\bmatch\b', blank):
        depth, j = 0, m.end()
        while j < len(blank):
            if blank[j] in '([':
                depth += 1
            elif blank[j] in ')]':
                depth -= 1
            elif blank[j] == '{' and depth == 0:
                break
            j += 1
        if j < len(blank):
            out.append(match_arms(c, j))
    return out


def alternatives(pattern):
    """The top-level alternatives of an arm's pattern, its guard left out."""
    pattern = split_top(pattern, ' if ')[0]
    return [p.lstrip('&').strip() for p in split_top(pattern, '|') if p.strip()]


def check_walks(name, bodies, enums, errors, where):
    """Every match over one of `enums` in `bodies` lists variants only (no `_`, no binding)."""
    count = {e: 0 for e in enums}
    for body in bodies:
        for arms in matches(body):
            alts = [a for pattern, _ in arms for a in alternatives(pattern)]
            for enum in enums:
                if any(a.startswith(enum + '::') for a in alts):
                    count[enum] += 1
                    bad = [a for a in alts if not a.startswith(enum + '::')]
                    if bad:
                        errors.append(f'{where}: {name} matches over {enum} with the arm {bad[0]!r}')
    return count


# Rule 206's units. Functions and macros are found by a parse of the code (comments and strings
# blanked), by their name, a raw identifier `r#name` counting as `name`: exactly one definition each.
# A unit runs from its first outer attribute (and its qualifiers) to its closing brace, so the
# attributes (a model's marker) and the signature are pinned with the body. Their direct callees
# that are specific to footprints are pinned too; general helpers of the pass (the MIR builders
# `insert_call`, `insert_check`, `model`, `unit_place`, the type queries `is_sized`, `needs_drop`,
# the generic allocation codegen) serve every check, and an edit there shows in every test.
WHOLE_FNS = [
    (FP, ['watched_fp_keeps_end', 'watched_fp_keep_check', 'watched_fp_kept', 'watched_fp_keep_src',
          'watched_fp_keeps_begin', 'watched_fp_keep', 'watched_fp_keep_where', 'watched_fp_keeps_done',
          'watched_fp_event', 'watched_fp_sim', 'watched_fp_kept_below_one',
          # Their callees in the library.
          'fp_keep_node', 'fp_keep_new', 'fp_range', 'fp_range_in', 'fp_after_call_event', 'fp_is_ub',
          'fp_is_unknown', 'fp_x_note']),
    (HK, ['checks_state_statics', 'codegen_havoc_statics_fn', 'reserved_name_statics',
          'havoc_writable']),
    (OP, ['codegen_nested_static_allocation', 'codegen_instance_pointer', 'codegen_static_pointer',
          'codegen_thread_local_pointer']),
    (FPM, ['ungated_exclusions', 'gate_mark', 'mark']),
    (CA, ['fp_excluded_gate_msg', 'is_frees_release',
          # The combinations of the lifted items (rule 210).
          'fp_combined_features', 'fp_lifted_kinds', 'fp_combination', 'fp_combined_gate_msg',
          'is_loop_contract_register_fn',
          # The calls that the checks cannot follow (rule 211) and the values that hold a function
          # pointer (rule 212).
          'fp_call_unresolved', 'holds_fn_pointer']),
    # Rule 205's notion of Kani's own definitions, which also keeps user code from writing Kani's
    # attributes (the markers of the checks' state), and the havoc's unsupported check.
    (AT, ['kani_defined', 'from_kani_expansion', 'from_kani_crate_expansion', 'is_kani_crate',
          'kani_library_dirs', 'check_kanitool_provenance']),
    (AS, ['codegen_assert_assume_false', 'codegen_assert_assume']),
    # Where the compiler runs the provenance check: after the analysis, with the aliasing checks.
    (KC, ['after_analysis'])]
WHOLE_MACROS = [(FP, ['wfp', 'wfp_m', 'wfp_calls'])]
# Units inside a function, each from its head (which occurs exactly once in the file's code) to the
# close of the first brace after it: the extraction of the footprint's marks, the lowering of a mark
# (the keeps' end checks of mark 8 and the gate of mark 5 and of the excluded marks, whose
# `let ungated = ...;` is the gate's lift test), and the interior mutability visitor of rule 3.
WHOLE_SPANS = [
    (CA, 'the FootprintMark arm of the action extraction', 'KaniModel::FootprintMark =>'),
    (CA, 'the FpMark arm of the lowering', 'Action::FpMark { phase } =>'),
    (MID, 'impl TyVisitor for FindUnsafeCell', "impl TyVisitor for FindUnsafeCell<'_>"),
    # The markers that the havoc's exclusion of the checks' state reads, `kanitool::fn_marker` only
    # (the method `KaniAttributes::fn_marker` has the same name, hence a head).
    (AT, 'attributes::fn_marker', 'pub(crate) fn fn_marker<T: CrateDef>(def: T) -> Option<String>')]
# The `cfg` attributes each file of a unit may have, each with the item it is on (any other one
# could keep a pinned item's text in the file while another item runs, or hide a twin, and a known
# one moved onto a pinned item would do the same); `kani_compiler.rs`, whose `cfg`s choose the
# back end, is left out of this test (its unit is found by a parse, with its attributes hashed).
# The `macro_rules!` each file may define (a macro can make a live copy of a pinned item that the
# parse does not see). And no function in them has a raw name, and no block comment nests.
KNOWN_CFGS = {HK: [('#[cfg(test)]', 'mod quantifier_safety_tests')]}
CFG_FREE = {KC}
KNOWN_MACROS = {FP: ['kani_aliasing_footprint', 'wfp', 'wfp_m', 'wfp_calls']}
QUALIFIER = re.compile(r'(?:\bpub\s*(?:\([^()]*\))?|\bconst|\basync|\bunsafe|\bextern|\bdefault)$')
CFG_ATTR = re.compile(r'#\s*!?\s*\[\s*cfg(?:_attr)?\s*\(')


def open_of(blank, i):
    """The index of the bracket that opens the one that closes at `i` (`blank`: strings blanked)."""
    depth = 0
    for j in range(i, -1, -1):
        ch = blank[j]
        if ch in ')]}':
            depth += 1
        elif ch in '([{':
            depth -= 1
            if depth == 0:
                return j
    return 0


def item_start(blank, i):
    """The start of the item whose keyword is at `i`, with its outer attributes and qualifiers."""
    j = i
    while True:
        k = j
        while k > 0 and blank[k - 1].isspace():
            k -= 1
        m = QUALIFIER.search(blank[max(0, k - 160):k])
        if m:
            j = k - (min(k, 160) - m.start())
            continue
        if k > 1 and blank[k - 1] == ']':
            o = open_of(blank, k - 1)
            if o > 0 and blank[o - 1] == '#':
                j = o - 1
                continue
        return j


def pattern_of(head):
    """A regex for `head` whatever the whitespace between its tokens."""
    return re.compile(r'\s*'.join(re.escape(part) for part in head.split()))


def body_or_end(blank, i):
    """From `i`, past an item's name: the index of its body's `{`, or of the `;` that ends a
    declaration, at bracket depth 0 (so a `;` inside an array type is not one)."""
    depth = 0
    for j in range(i, len(blank)):
        ch = blank[j]
        if ch in '([':
            depth += 1
        elif ch in ')]':
            depth -= 1
        elif depth == 0 and ch in '{;':
            return j
    return len(blank) - 1


def definitions(blank, kind, name):
    """The starts of the definitions of `name` (`fn` or `macro_rules!`), a raw identifier counting."""
    key = r'\bfn\s+(?:r#)?' if kind == 'fn' else r'\bmacro_rules!\s*(?:r#)?'
    return [m for m in re.finditer(key + re.escape(name) + r'\b', blank)]


def whole_units(root, errors):
    """The units rule 206 pins whole, by (file, name), with their normalized text."""
    out = {}
    texts = {}
    for rel in {unit[0] for unit in WHOLE_FNS + WHOLE_MACROS + WHOLE_SPANS}:
        cl = clean(open(os.path.join(root, rel)).read())
        texts[rel] = (cl, blank_strings(cl))
    for kind, table in [('fn', WHOLE_FNS), ('macro', WHOLE_MACROS)]:
        for rel, names in table:
            cl, blank = texts[rel]
            for name in names:
                found = definitions(blank, kind, name)
                if len(found) != 1:
                    errors.append(f'{rel}: {len(found)} definitions of `{name}` (a raw identifier '
                                  f'counts as its name), not one (rule 206)')
                    out[(rel, name)] = ''
                    continue
                m = found[0]
                at = body_or_end(blank, m.end())
                end = at if blank[at] == ';' else close_of(cl, at, blank)
                out[(rel, name)] = code(cl[item_start(blank, m.start()):end + 1])
    for rel, label, head in WHOLE_SPANS:
        cl, blank = texts[rel]
        found = list(pattern_of(head).finditer(blank))
        if len(found) != 1:
            errors.append(f'{rel}: `{head}` occurs {len(found)} times, not once (rule 206)')
            out[(rel, label)] = ''
            continue
        start = found[0].start()
        brace = blank.find('{', found[0].end())
        out[(rel, label)] = code(cl[start:close_of(cl, brace, blank) + 1])
    return out


# Outside block comments: line comments, strings and char literals, which can hold `/*`, and the
# start of a block comment; inside one, only its start and its end are tokens (as for rustc).
OUTSIDE = re.compile(r'//[^\n]*|(?<![A-Za-z0-9_])b?r(?P<h>#*)".*?"(?P=h)|b?"(?:\\.|[^"\\])*"'
                     r"|'(?:\\.|[^\\'\n])'|/\*", re.S)
INSIDE = re.compile(r'/\*|\*/')


def nests_block_comments(text):
    """Whether a block comment of `text` holds another one: rustc nests them, `clean()` does not, so
    a pinned text inside `/* /* */ ... */` would be dead code the checks still read."""
    depth, i = 0, 0
    while True:
        m = (INSIDE if depth else OUTSIDE).search(text, i)
        if m is None:
            return False
        i = m.end()
        if m.group() == '/*':
            depth += 1
            if depth > 1:
                return True
        elif m.group() == '*/':
            depth -= 1


def hygiene(root, errors):
    """Rule 206's files: no `cfg` attribute but the known ones, each on its own item, no macro but
    the known ones, no function with a raw name, and no nested block comment."""
    files = {unit[0] for unit in WHOLE_FNS + WHOLE_MACROS + WHOLE_SPANS} | {REP}
    for rel in sorted(files):
        raw = open(os.path.join(root, rel)).read()
        cl = clean(raw)
        blank = blank_strings(cl)
        cfgs = []
        for m in CFG_ATTR.finditer(blank):
            o = blank.index('[', m.start())
            e = close_of(cl, o, blank)
            cfgs.append((code(cl[m.start():e + 1]), code(blank[e + 1:e + 200])))
        known = KNOWN_CFGS.get(rel, [])
        placed = len(cfgs) == len(known) and all(
            any(attr == k and item.startswith(head) for k, head in known) for attr, item in cfgs)
        if rel not in CFG_FREE and not placed:
            errors.append(f'{rel}: `cfg` attributes {[a for a, _ in cfgs]}, not the known {known} on '
                          f'their items: a `cfg` can keep a pinned text in the file while another item '
                          f'runs (rule 206)')
        macros = sorted(re.findall(r'\bmacro_rules!\s*(?:r#)?(\w+)', blank))
        if macros != sorted(KNOWN_MACROS.get(rel, [])):
            errors.append(f'{rel}: macros {macros}, not the known {KNOWN_MACROS.get(rel, [])}: a macro '
                          f'can make a live copy of a pinned item (rule 206)')
        if re.search(r'\bfn\s+r#', blank):
            errors.append(f'{rel}: a function with a raw name, which can stand beside a pinned one (rule 206)')
        if nests_block_comments(raw):
            errors.append(f'{rel}: a nested block comment, which can hold a pinned text as dead code (rule 206)')
    # Each pinned model's marker names one function of the library.
    library = [rel for d in [os.path.join('library', 'kani_core', 'src'), os.path.join('library', 'kani', 'src')]
               for rel in rs_files(root, d)]
    written = [marker for rel in library for marker in facts(root, rel)['markers']]
    cl = clean(open(os.path.join(root, FP)).read())
    blank = blank_strings(cl)
    for name in dict(WHOLE_FNS)[FP]:
        found = definitions(blank, 'fn', name)
        if len(found) != 1:
            continue
        span = cl[item_start(blank, found[0].start()):found[0].start()]
        for marker in re.findall(r'fn_marker\s*=\s*"([^"]+)"', span):
            n = written.count(marker)
            if n != 1:
                errors.append(f'the marker `{marker}` of `{name}` is on {n} items of the library, not one '
                              f'(rule 206)')


# Rule 209's sources: what the compiler, the driver and the libraries build.
SOURCES = [os.path.join('kani-compiler', 'src'), os.path.join('kani-driver', 'src'),
           os.path.join('kani_metadata', 'src'), os.path.join('cprover_bindings', 'src'),
           os.path.join('library', 'kani', 'src'), os.path.join('library', 'kani_core', 'src'),
           os.path.join('library', 'kani_macros', 'src'), os.path.join('library', 'std', 'src')]
CFG_ATTR_ONLY = re.compile(r'#\s*!?\s*\[\s*cfg_attr\s*\(')


# The facts of one source file that the rules over whole trees need (rule 209's errors, the counts of
# `COUNTED`, the markers it writes): they depend only on the file's path and content, so a mutant run
# of the checks (`site_mutants.py`) reuses them, by a hash of the content and of this script, from
# the directory in `KANI_SITE_CHECK_CACHE`; and a run computes each file's once.
COUNTED = (r'\bstatic_instances\b', r'Symbol::static_variable\(', r'\bensure_global_var\(',
           r'\bcheck_kanitool_provenance\(', r'\bfn\s+(?:r#)?mark\b')
SCRIPT_HASH = hashlib.sha256(open(os.path.abspath(__file__), 'rb').read()).hexdigest()
FACTS = {}


def r209_errors(rel, raw, cl, blank):
    """Rule 209's errors of one file (see `built_sources`)."""
    out = []
    if re.search(r'#\s*!?\s*\[\s*path\s*=', blank):
        out.append(f'{rel}: a module read from another file (`#[path]`, rule 209)')
    if re.search(r'\binclude\s*!', blank):
        out.append(f'{rel}: a file pasted in (`include!`, rule 209)')
    for m in CFG_ATTR_ONLY.finditer(blank):
        o = blank.index('[', m.start())
        body = blank[blank.index('(', m.start()) + 1:close_of(cl, o, blank)]
        if re.search(r'\bpath\s*=', body) or re.search(r'\bcfg\s*\(', body):
            out.append(f'{rel}: a `cfg_attr` that gives an item a path or a `cfg` (rule 209)')
    if nests_block_comments(raw):
        out.append(f'{rel}: a nested block comment (rule 209)')
    name = os.path.basename(rel)
    if re.match(r'aliasing.*monitor.*\.rs$', name) and rel.startswith(os.path.join('library', 'kani_core')):
        # Verus's ghost code only: `#[cfg(verus_keep_ghost)]` on a `proof!` or `proof_decl!` block;
        # `cfg_attr` chooses attributes; no `cfg!`.
        for m in CFG_ATTR.finditer(blank):
            o = blank.index('[', m.start())
            e = close_of(cl, o, blank)
            attr = code(cl[m.start():e + 1])
            if 'verus_keep_ghost' not in attr or attr.startswith('#[cfg_attr'):
                continue
            ghost = re.match(r'\s*(?:proof|proof_decl)!', blank[e + 1:])
            if attr != '#[cfg(verus_keep_ghost)]' or not ghost:
                out.append(f'{rel}: `{attr}` on other than Verus\'s ghost code, which can make Verus and Kani '
                           f'build different items (rule 209)')
        if re.search(r'\bcfg!\s*\(\s*[^)]*verus_keep_ghost', blank):
            out.append(f'{rel}: `cfg!` of `verus_keep_ghost`, which can make Verus and Kani run different code '
                       f'(rule 209)')
    return out


def facts(root, rel):
    """The facts of the file `rel` (relative to `root`)."""
    data = open(os.path.join(root, rel), 'rb').read()
    key = hashlib.sha256(SCRIPT_HASH.encode() + b'\0' + rel.encode() + b'\0' + data).hexdigest()
    if key in FACTS:
        return FACTS[key]
    cache = os.environ.get('KANI_SITE_CHECK_CACHE')
    path = os.path.join(cache, key + '.json') if cache else None
    if path and os.path.exists(path):
        FACTS[key] = json.load(open(path))
        return FACTS[key]
    raw = data.decode()
    cl = clean(raw)
    blank = blank_strings(cl)
    text = code(cl)
    out = {'r209': r209_errors(rel, raw, cl, blank),
           'counts': [len(re.findall(pattern, text)) for pattern in COUNTED],
           'markers': re.findall(r'fn_marker\s*=\s*"([^"]+)"', cl)}
    if path:
        os.makedirs(cache, exist_ok=True)
        tmp = f'{path}.{os.getpid()}.tmp'
        json.dump(out, open(tmp, 'w'))
        os.replace(tmp, path)
    FACTS[key] = out
    return out


def rs_files(root, top):
    """The `.rs` files under `top`, relative to `root`, in the walk's order, sorted in each directory."""
    for dp, _, fs in os.walk(os.path.join(root, top)):
        for f in sorted(fs):
            if f.endswith('.rs'):
                yield os.path.relpath(os.path.join(dp, f), root)


def built_sources(root, errors):
    """Rule 209: the files the checks read are the ones the compiler builds. No module is read from
    another file (`#[path]`, also through `cfg_attr`) and no file is pasted into another (`include!`),
    which no source does today; no `cfg_attr` puts a `cfg` on an item; no block comment nests; and in
    the monitor that Verus proves, `verus_keep_ghost` only chooses attributes (`cfg_attr`) or keeps
    Verus's ghost code (`proof!`), never an item, so Verus and Kani build the same functions."""
    for top in SOURCES:
        for rel in rs_files(root, top):
            errors.extend(facts(root, rel)['r209'])


def counts(root, top, pattern):
    """The number of matches of `pattern` (one of `COUNTED`) in the code (comments blanked) of each
    `.rs` file under `top`, by file, for the files with any."""
    index = COUNTED.index(pattern)
    out = {}
    for rel in rs_files(root, top):
        n = facts(root, rel)['counts'][index]
        if n:
            out[rel] = n
    return out


def main(root):
    errors = []
    read = lambda rel: open(os.path.join(root, rel)).read()
    fpm_text, ca_text = read(FPM), read(CA)
    fpm, ca, fp, wa = fns_of(fpm_text), fns_of(ca_text), fns_of(read(FP)), fns_of(read(WA))
    chk, rep, con = code(clean(read(CHK))), code(clean(read(REP))), fns_of(read(CON))

    # 1. The macros' walks, the keep kinds and the exclusion bits.
    walked = {}
    for rel in [FPM, CHK, REP]:
        for name, bodies in fns_of(read(rel)).items():
            where = os.path.basename(rel)
            count = check_walks(name, bodies, ['FpItem', 'Kept', 'SrcRoot'], errors, where)
            if count['FpItem']:
                walked[name] = walked.get(name, 0) + count['FpItem']
            for body in bodies:
                for m in re.finditer(r'if let FpItem::(\w+)', body):
                    if not re.compile(r'if let FpItem::Cond \{ then, els, \.\. \} = item \{ (\w+)\(then, '
                                      r'(\w+)\); \1\(els, \2\); continue; \}').match(body, m.start()):
                        errors.append(f'{where}: {name} filters footprint items with `if let '
                                      f'FpItem::{m.group(1)}` other than a condition\'s walk')
                for m in re.finditer(r'matches!\(', body):
                    if 'FpItem::' in body[m.end() - 1:close_of(body, m.end() - 1) + 1]:
                        errors.append(f'{where}: {name} filters footprint items with `matches!`')
    for name in ['number_keeps', 'item_srcs', 'collect_rets', 'resolve_same_rets', 'keep_sources',
                 'kept', 'stub_tail', 'freed_args', 'accesses', 'ungated_exclusions', 'prepass']:
        if name not in walked:
            errors.append(f'footprint.rs: {name} has no match over footprint items')
    ks = one(fpm, 'keep_src', errors, 'footprint.rs')
    if ks is not None and ks != ('{ match kept { Kept::New { src, source, .. } | Kept::SameSrc { src, '
                                 'source } => Some((src, *source)), Kept::SameRet { .. } => None, } }'):
        errors.append('footprint.rs: keep_src does not give the source of every keep that has one')
    kk = one(fpm, 'keep_kind', errors, 'footprint.rs')
    if kk is not None and not in_order(kk, [
            'Kept::New { shared, perm, .. } => { (if *shared { KIND_SHR } else { KIND_MUT }, '
            'perm.unwrap_or(PERM_LAZY), 0) }', 'Kept::SameSrc { .. } => (KIND_SAME_SRC, PERM_LAZY, 0),',
            'Kept::SameRet { other, .. } => (KIND_SAME_RET, PERM_LAZY, *other),']):
        errors.append('footprint.rs: keep_kind does not give every kind of keep its kind')
    # The exclusion walk: an exhaustive match over the kinds of items and keeps, no wildcard (rule
    # 208, and pinned whole by rule 206).
    gm = one(fpm, 'gate_mark', errors, 'footprint.rs')
    if gm is not None and gm != ('{ match self.ungated_exclusions() { 0 => MARK_GATE, reasons => '
                                 'MARK_GATE_EXCLUDED | reasons, } }'):
        errors.append('footprint.rs: the gate\'s mark does not carry the exclusion bits')
    srcs = one(fpm, 'item_srcs', errors, 'footprint.rs')
    if srcs is not None and not in_order(srcs, [
            'FpItem::Access { src, source, .. } | FpItem::Free { src, source, .. } => { vec![(src, '
            'Some(source))] }', 'FpItem::Keep { kept: Kept::New { src, source, .. }, .. } | FpItem::Keep '
            '{ kept: Kept::SameSrc { src, source }, .. } => vec![(src, Some(source))],']):
        errors.append('footprint.rs: item_srcs does not number the source of every item that has one')

    # 2. Keep sources.
    src = one(fpm, 'keep_sources', errors, 'footprint.rs')
    if src is not None and not in_order(src, [
            'FpItem::Keep { kept, keep, .. } => { if let Some((src, _)) = keep_src(kept) { let (holder, '
            '_) = src_holder(src); let literal = Literal::u8_suffixed(*keep); out.extend(quote!( '
            'kani::internal::footprint_keep_source(#holder, #literal); )); } '
            'out.extend(Footprint::wheres(kept, *keep, false)); }',
            'FpItem::Cond { then, els, id, .. } => { let ident = cond_ident(*id); let then = '
            'emit(then); let els = emit(els); out.extend(quote!(if #ident { #then } else { #els })); }']):
        errors.append('footprint.rs: the proof does not record the source of every keep in the items\' '
                      'condition tree')
    if not in_order(chk, ['let begin = mark(0);', 'let sources = footprint.keep_sources();',
                          'let sim = footprint.accesses(PHASE_SIM);', 'let sim_end = mark(1);',
                          '#begin #statics #prepass #frees #sources #sim #sim_end']) or \
            chk.count('footprint.keep_sources()') != 1 or chk.count('#sources') != 1:
        errors.append('check.rs: the keeps\' sources are not recorded once, between marks 0 and 1, '
                      'before the simulation')
    tail = one(fpm, 'stub_tail', errors, 'footprint.rs')
    if tail is not None and 'let src = match keep_src(kept) { Some((src, _)) => src_holder(src).0, ' \
            'None => quote!(#ident), };' not in tail:
        errors.append('footprint.rs: the stub\'s keep does not read the holder the proof records')
    sh = one(fpm, 'src_holder', errors, 'footprint.rs')
    if sh is not None and not in_order(sh, [
            'SrcRoot::Arg(_) if is_field_source(src) => { let holder = holder_ident(src.holder); '
            '(quote_spanned!(*span=> #holder), FLAG_FIELD) }',
            'SrcRoot::Arg(root) => (quote_spanned!(*span=> &raw const #root), 0),',
            'SrcRoot::Static(_, index) => { let ident = static_ident(*index); '
            '(quote_spanned!(*span=> &raw const #ident), 1) }']):
        errors.append('footprint.rs: src_holder does not give each source its holder and flags')
    if not in_order(rep, ['#begin #(#asserts)* #statics #prepass #saves #place #place_end #events #end '
                          '#(#rest_of_before)* #(#after)* #recv_move #tail #result']):
        errors.append('replace.rs: the stub\'s prepass, saves and replay do not come before its gate '
                      'and havoc, or its tail not last')
    fa = one(ca, 'footprint_actions', errors, 'check_aliasing.rs')
    if fa is not None:
        if not in_order(fa, [
                'KaniModel::FootprintKeepSource => { let Some(keep) = args.get(1).and_then(const_uint) '
                'else { return unsupported("its keep is not given by constants"); }; return match '
                'self.fp_pointer(body, &args[0]) { Ok(pointer) => vec![Action::FpKeepSrc { tag: '
                'pointer.tag, keep: keep as u8 }], Err(msg) => unsupported(&msg), }; }',
                'KaniModel::FootprintKeepWhere => {',
                'else { return unsupported("its `where` clause is not given by constants"); };',
                'let pointer = match self.fp_pointer(body, &args[0]) { Ok(pointer) => pointer, '
                'Err(msg) => return unsupported(&msg), };',
                'KaniModel::FootprintKept | KaniModel::FootprintKeepStub => {',
                'else { return unsupported("its keep is not given by constants"); };',
                'let kept = match self.fp_pointer(body, &args[0]) { Ok(pointer) => pointer, Err(msg) => '
                '{ return unsupported(&msg.replace("its source", "a pointer it keeps")); } };',
                'if !stub { return vec![Action::FpKept {',
                'let src = match self.fp_pointer(body, &args[1]) { Ok(pointer) => pointer.tag, Err(msg) '
                '=> return unsupported(&msg), };']):
            errors.append('check_aliasing.rs: a keep hook\'s lowering does not fail closed where it '
                          'cannot find its pointers or its numbers')
        for hook in ['FootprintKeepSource', 'FootprintKeepWhere', 'FootprintKept']:
            i = fa.find('KaniModel::' + hook)
            j = fa.find('KaniModel::', i + len(hook) + 12)
            arm = fa[i:j if j > 0 else len(fa)]
            if re.search(r'return vec!\[\]|=> vec!\[\]', arm):
                errors.append(f'check_aliasing.rs: the lowering of {hook} returns no action')
    fpp = one(ca, 'fp_pointer', errors, 'check_aliasing.rs')
    if fpp is not None and not in_order(fpp, [
            'let (Operand::Copy(src) | Operand::Move(src)) = holder_ptr else { return Err("its source '
            'is a constant".to_string()); };',
            'let suffix = if is_pointer(holder_ty) { vec![] } else { let mut paths = '
            'self.flat_paths(holder_ty).into_iter(); match (paths.next(), paths.next()) { (Some(path), '
            'None) => path, (None, _) => return Err("its source holds no pointer".to_string()), '
            '(Some(_), Some(_)) => {',
            'if !guard.is_empty() { return Err("its source is a pointer inside an enum".to_string()); }']):
        errors.append('check_aliasing.rs: fp_pointer accepts a constant, several pointers or one inside '
                      'an enum')

    # 3. Keep kinds and the stub's keeps.
    cr = one(fpm, 'collect_rets', errors, 'footprint.rs')
    if cr is not None and not in_order(cr, [
            'FpItem::Keep { target: KeepTarget::Ret(path), kept, keep, .. } if !matches!(kept, '
            'Kept::SameRet { .. }) => { out.push((path.clone(), *keep)) }',
            'FpItem::Cond { then, els, .. } => { collect_rets(then, out); collect_rets(els, out); }']):
        errors.append('footprint.rs: collect_rets lists a `same(ret...)` keep, or skips a condition')
    rr = one(fpm, 'resolve_same_rets', errors, 'footprint.rs')
    if rr is not None and not in_order(rr, [
            'FpItem::Keep { kept: Kept::SameRet { path, other }, span, .. } => { match '
            'rets.iter().find(|(known, _)| known == path) { Some((_, keep)) => *other = *keep, None => '
            '{ return Err(syn::Error::new(',
            'FpItem::Cond { then, els, .. } => { resolve_same_rets(then, rets)?; '
            'resolve_same_rets(els, rets)?; }']):
        errors.append('footprint.rs: resolve_same_rets leaves a `same(ret...)` keep unresolved')
    if tail is not None and not in_order(tail, [
            'FpItem::Keep { target, kept, id, keep, .. } if matches!(kept, Kept::SameRet { .. }) == '
            'same_rets => {',
            'if !#ident.is_null() { kani::internal::footprint_keep_stub( #ident, #src, #keep, #kind, '
            '#perm, #other, ); }',
            'let keeps_begin = mark(MARK_TAIL); let keeps = emit(&self.items, false); let same_rets = '
            'emit(&self.items, true); let keeps_end = mark(MARK_KEEPS_END);',
            'quote!({ #keeps_begin #keeps #same_rets #keeps_end #release })']):
        errors.append('footprint.rs: the stub\'s keeps are not between the tail\'s marks, '
                      '`same(ret...)` last, each where the kept address is not null')
    er = one(fns_of(read(REP)), 'expand_replace', errors, 'replace.rs')
    if er is not None and not in_order(er, [
            'let tail = stmts.iter().position(is_stub_tail).map(|index| stmts.remove(index));',
            'if let Some(tail) = tail { let at = body.block.stmts.len().saturating_sub(1); '
            'body.block.stmts.insert(at, tail); }']):
        errors.append('replace.rs: the stub\'s tail does not stay last, before the result')
    ca_code = code(clean(ca_text))
    m = ca_code.find('Action::FpKeep { src, ptr, pointee, keep, kind, perm, cell_mask, freeze, other } '
                     '=> {')
    low = ca_code[m:close_of(ca_code, ca_code.find('=> {', m) + 3) + 1] if m >= 0 else ''
    if not in_order(low, [
            'let model = self.model(KaniModel::WatchedFpKeep, vec![pointee]); let tag = '
            'body.new_local(Ty::unsigned_ty(UintTy::U8), span, Mutability::Not); '
            'body.insert_call(&model, source, position, args, Place::from(tag));',
            'if self.pass.footprints_ungated { self.insert( body, Action::FpEscapeKeep { place: '
            'ptr.clone() }, source, position, ); }',
            'Action::StoreTag { place: ptr, tag: TagValue::Local(tag), guard: vec![], outlives_frame: '
            'true, },']) or ca_code.count('KaniModel::WatchedFpKeep, vec![pointee]') != 1:
        errors.append('check_aliasing.rs: the stub\'s keep does not store its tag at the kept place')
    keep = one(fp, 'watched_fp_keep', errors, 'aliasing_footprint.rs')
    if keep is not None and not in_order(keep, [
            'let tag = if kind == FP_SAME_SRC { src } else if kind == FP_SAME_RET { if f.sk_seen & (1u8 '
            '<< other) != 0 { f.sk_tag[other as usize] } else { watched_m::WATCHED_UNKNOWN_TAG } } else '
            'if (kind == FP_KEEP_MUT) | (kind == FP_KEEP_SHR) { fp_keep_new(src, ptr, kind, perm, '
            'f.sk_where[k], cell_mask, freeze) } else { watched_m::WATCHED_UNKNOWN_TAG };']):
        errors.append('aliasing_footprint.rs: the stub\'s keep gives a known tag to a kind the macros '
                      'do not make')
    kc = one(fp, 'watched_fp_keep_check', errors, 'aliasing_footprint.rs')
    if kc is not None and not in_order(kc, [
            'if (wfp_calls!(spec) != 0) | (f.depth != 1) | !f.begun { return; }',
            'if f.pk_seen & f.pk_in_object & bit == 0 { return; }',
            'let keeps = (kind == FP_KEEP_MUT) | (kind == FP_KEEP_SHR);',
            'let ok = if keeps {', 'watched_m::watched_fp_keep_verdict(',
            '} else { let below = watched_m::watched_below(tag); let same_ok = if kind == FP_SAME_SRC '
            '{ tag == src } else if kind == FP_SAME_RET { (f.pk_seen & (1u8 << other) != 0) && (tag == '
            'f.pk_tag[other as usize]) } else { false };',
            'same_ok & (!w_body | (kind != FP_SAME_SRC)) };', 'f.pk_ok = f.pk_ok & ok;']):
        errors.append('aliasing_footprint.rs: the proof\'s keep check passes a kind the macros do not '
                      'make, or a `same(...)` keep without its test')

    # 4. Declared nodes and `where` clauses.
    producers = sorted(n for n, bs in fp.items() for b in bs if re.search(r'\bfp_keep_node\(', b)
                       and n != 'fp_keep_node')
    if producers != ['fp_keep_new', 'watched_fp_kept']:
        errors.append(f'aliasing_footprint.rs: the declared node is computed by {producers}')
    node = one(fp, 'fp_keep_node', errors, 'aliasing_footprint.rs')
    if node is not None and 'let node = if covers { if perm == lazy { retag } else { perm } } else if ' \
            'where_perm != lazy { where_perm } else { retag };' not in node:
        errors.append('aliasing_footprint.rs: fp_keep_node does not choose the `as`, `where` or new '
                      'borrow\'s permission in that order')
    kw = one(fp, 'watched_fp_keep_where', errors, 'aliasing_footprint.rs')
    if kw is not None and not in_order(kw, [
            'if (wfp_calls!(spec) != 0) | (!stub & ((f.depth != 1) | !f.begun)) { return; }',
            'if stub { if covers & (f.sk_where[k] == lazy) { f.sk_where[k] = perm; } } else if covers & '
            '(f.pk_where[k] == lazy) { f.pk_where[k] = perm; }']):
        errors.append('aliasing_footprint.rs: a `where` clause goes to the wrong record, or not the '
                      'first covering one')
    if tail is not None and 'let wheres = Footprint::wheres(kept, *keep, true);' not in tail:
        errors.append('footprint.rs: the stub\'s keeps do not take their `where` clauses')

    # 5. The proof's keep records.
    writers = {
        'pk_src': ['watched_fp_keep_src'], 'pk_where': ['watched_fp_begin', 'watched_fp_keep_where'],
        'pk_tag': ['watched_fp_kept'], 'pk_kind': ['watched_fp_kept'], 'pk_other': ['watched_fp_kept'],
        'pk_node': ['watched_fp_kept'], 'pk_in_object': ['watched_fp_kept'],
        'pk_seen': ['watched_fp_begin', 'watched_fp_init', 'watched_fp_kept'],
        'pk_cell': ['watched_fp_begin', 'watched_fp_kept'],
        'pk_ok': ['watched_fp_begin', 'watched_fp_keep_check'],
        'pk_below_w': ['watched_fp_begin', 'watched_fp_keep_check'],
    }
    for field, expected in writers.items():
        found = sorted({n for n, bs in fp.items() for b in bs
                        if re.search(r'\bf\.' + field + r'(\[[^\]]*\])? = ', b)})
        if found != sorted(expected):
            errors.append(f'aliasing_footprint.rs: {field} is written by {found}, not {expected}')
    for name in ['watched_fp_keep_src', 'watched_fp_kept']:
        body = one(fp, name, errors, 'aliasing_footprint.rs')
        if body is not None and 'if (wfp_calls!(spec) != 0) | (f.depth != 1) | !f.begun { return; }' \
                not in body:
            errors.append(f'aliasing_footprint.rs: {name} writes outside the proof\'s top-level call')
    begin = one(fp, 'watched_fp_begin', errors, 'aliasing_footprint.rs')
    if begin is not None and not in_order(begin, [
            'f.freed = false; f.pk_where = [watched_m::WATCHED_FP_PERM_LAZY; FP_MAX_KEEPS]; f.pk_seen = '
            '0; f.pk_cell = 0; f.pk_ok = true; f.pk_below_w = 0;', 'f.begun = true;']):
        errors.append('aliasing_footprint.rs: the proof\'s start does not clear the keep records the '
                      'check tests')
    kp = one(fpm, 'kept', errors, 'footprint.rs')
    if kp is not None and not in_order(kp, [
            'if !#ident.is_null() { kani::internal::footprint_kept(#ident, #keep, #kind, #perm, '
            '#other); }',
            'FpItem::Cond { then, els, id, .. } => { let ident = cond_ident(*id); let then = '
            'emit(then); let els = emit(els); out.extend(quote!(if #ident { #then } else { #els })); }']):
        errors.append('footprint.rs: the proof\'s kept records are not in the items\' condition tree')
    if not in_order(chk, ['let kept_begin = (footprint.keeps > 0).then(|| mark(MARK_KEPT)); '
                          'let kept = footprint.kept();',
                          'let keep_checks = (footprint.keeps > 0).then(|| mark(8)); let check = mark(2);',
                          '#sim_end #(#rest_of_body)* #kept_begin #kept #keep_checks #check #return_expr']) or \
            chk.count('footprint.kept()') != 1:
        errors.append('check.rs: the kept records are not made once, after the body and before the '
                      'keeps\' check and the end check')

    # 6. Frees.
    if not in_order(code(clean(fpm_text)), [
            '"frees" => { let (src, _) = parse_src(&content, false)?;',
            'if matches!(src.root, SrcRoot::Static(..)) || !src.fields.is_empty() { return '
            'Err(syn::Error::new(']):
        errors.append('footprint.rs: `frees` accepts a static or a field')
    fr = one(fpm, 'freed_args', errors, 'footprint.rs')
    if fr is not None and not in_order(fr, [
            'FpItem::Free { src, .. } => match &src.root { SrcRoot::Arg(root) => '
            'out.push(root.to_string()), SrcRoot::Static(..) => unreachable!(',
            'FpItem::Cond { then, els, .. } => { walk(then, out); walk(els, out); }']):
        errors.append('footprint.rs: freed_args skips a `frees` item')
    if 'let saves = footprint.frees_saves(&args, receiver.is_some());' not in rep:
        errors.append('replace.rs: the stub does not save the freed arguments')
    sv = one(fpm, 'frees_saves', errors, 'footprint.rs')
    if sv is not None and not in_order(sv, ['let freed = self.freed_args();',
                                            '::core::ptr::read(&raw const #arg)']):
        errors.append('footprint.rs: the stub does not save a copy of each freed argument')
    if tail is not None and not in_order(tail, [
            'let forgets = args.iter().map(|arg| { if freed.contains(&arg.to_string()) { let saved = '
            'freed_ident(&arg.to_string()); quote!(::core::mem::drop(#saved); '
            '::core::mem::forget(#arg);) } else { quote!(::core::mem::forget(#arg);) } });']) or \
            (tail is not None and tail.count('::core::mem::drop(') != 2):
        errors.append('footprint.rs: the stub drops something other than the saved `Box` of a freed '
                      'argument')
    ac = one(fpm, 'accesses', errors, 'footprint.rs')
    if ac is not None and not in_order(ac, [
            'FpItem::Access { write, src, range, id, source } => { let (holder, flags) = '
            'src_holder(src);',
            'FpItem::Free { src, source, .. } => { let (holder, flags) = src_holder(src); '
            'out.extend(item( holder, src.span, quote!(0usize), quote!(0usize), phase, UNIT_FREE, true, '
            '*source, flags, )); }']):
        errors.append('footprint.rs: the replay of an item does not go through its source\'s holder, '
                      'or that of a `frees` item not as a deallocation')
    if fa is not None and not in_order(fa, [
            'if unit == 4 { let boxed = matches!(holder_ty.kind().rigid(), Some(RigidTy::Adt(def, _)) if '
            'def.is_box()); if !boxed { return unsupported(',
            'if !rustc_internal::internal(self.tcx, holder_ty).is_box_global(self.tcx) { return '
            'unsupported(',
            'if !self.is_sized(pointee) || self.needs_drop(pointee) { return unsupported(']):
        errors.append('check_aliasing.rs: `frees` accepts something other than a `Box` of the global '
                      'allocator whose pointee is sized and needs no drop')
    # The stub's deallocation event is a deallocation; its result goes through the runs' poison
    # and prune modes (`watched_poison`), counted as a write and a deallocation, which mask a result
    # only after an earlier report of the same execution.
    ev = one(fp, 'watched_fp_event', errors, 'aliasing_footprint.rs')
    if ev is not None and 'let free = unit == FP_UNIT_FREE; let code = if free { ' \
            'watched_m::watched_dealloc_hint(s, tag, may_wild) } else { ' \
            'watched_m::watched_access_hint(s, tag, is_write, may_wild) }; watched_poison(code, ' \
            'is_write | free, free) }' not in ev:
        errors.append('aliasing_footprint.rs: the stub\'s deallocation event is not a deallocation')
    sim = one(fp, 'watched_fp_sim', errors, 'aliasing_footprint.rs')
    if sim is not None and not in_order(sim, [
            'let free = unit == FP_UNIT_FREE;',
            'let dealloc_violation = free & (protected != 0); f.freed = f.freed | free;',
            'f.sim_ub = f.sim_ub | fp_is_ub(code) | violation | dealloc_violation;']):
        errors.append('aliasing_footprint.rs: the simulation of a `frees` item does not check the '
                      'strong protectors, or marks other items as frees')
    ta = one(ca, 'terminator_actions', errors, 'check_aliasing.rs')
    if ta is not None and ('if let Some(instance) = direct_callee(body, func) && '
                           'matches!(rust_alloc_fn(instance), Some("__rust_dealloc" | "__rust_realloc")) '
                           '{ before.push(Action::Dealloc { ptr: raw_ptr_arg(&args[0], body.locals()), '
                           'tag: self.operand_tag(&args[0]), size: args[1].clone(), }); }') not in ta:
        errors.append('check_aliasing.rs: a call of `__rust_dealloc` or `__rust_realloc` is not a '
                      'deallocation')
    raf = one(ca, 'rust_alloc_fn', errors, 'check_aliasing.rs')
    if raf is not None and raf != ('{ if !instance.is_foreign_item() { return None; } let name = '
                                   'instance.trimmed_name(); crate::kani_middle::RUST_ALLOC_FNS.into_iter()'
                                   '.find(|known| *known == name) }'):
        errors.append('check_aliasing.rs: rust_alloc_fn does not recognize the allocator\'s functions')
    fu = one(fp, 'fp_free_undecided', errors, 'aliasing_footprint.rs')
    if fu is not None and 'let f = wfp!(); (f.depth != 0) & ' \
            '!watched_m::watched_fp_after_call_allocated(&f.after_call) & !f.freed }' not in fu:
        errors.append('aliasing_footprint.rs: a deallocation in a proof is decided without a `frees` '
                      'replay')
    freed_setters = sorted({n for n, bs in fp.items() for b in bs if re.search(r'\bf\.freed = ', b)})
    if freed_setters != ['watched_fp_begin', 'watched_fp_init', 'watched_fp_sim']:
        errors.append(f'aliasing_footprint.rs: `freed` is set by {freed_setters}')
    dealloc = [b for n, bs in wa.items() for b in bs if 'fp && fp_free_undecided()' in b]
    if len(dealloc) != 1 or not in_order(dealloc[0], [
            'if fp && fp_free_undecided() { return FP_UNKNOWN_FREE; } m::watched_dealloc_hint(s, tag, '
            'may_wild)']):
        errors.append('aliasing_watched.rs: the deallocation wrapper decides a deallocation in a proof '
                      'before the `frees` test')
    # The targets are evaluated with the footprint's other clauses, before the body (`#frees`, between
    # marks 0 and 1), into the locals that the modifies wrapper's tuple then holds.
    if not in_order(chk, ['let freed = footprint.freed_args(); let mut bindings = TokenStream2::new(); if '
                          'freed.is_empty() { return bindings; }',
                          'for (arg, local) in freed.iter().zip(&targets) {',
                          'bindings.extend(quote!(let #local = #target;)); }',
                          'for local in &targets { values.elems.push(parse_quote!(#local)); }']) or \
            chk.count('kani::internal::FootprintFrees(') != 1 or chk.count('#frees') != 1:
        errors.append('check.rs: the proof\'s write set does not add a `frees` target for exactly the '
                      'freed arguments')
    frees_types = [b for n, bs in con.items() for b in bs if 'FootprintFrees' in b]
    if len(frees_types) != 1 or not in_order(frees_types[0], [
            'let is_frees = |ty: &rustc_public::ty::Ty| match ty.kind() { '
            'TyKind::RigidTy(RigidTy::Adt(def, _)) => { def.trimmed_name() == "FootprintFrees" && '
            'crate::kani_middle::attributes::kani_defined(', '_ => false, };',
            'let frees: Vec<_> = modifies_tys .iter() .enumerate() .filter(|(_, ty)| is_frees(ty))',
            '.filter(|(_, ty)| !is_frees(ty))']):
        errors.append('contract.rs: the contract\'s frees targets are not exactly the `frees` values')

    # 7. Statics.
    st = one(fpm, 'statics', errors, 'footprint.rs')
    if st is not None and 'let #ident = unsafe { &raw const #path };' not in st:
        errors.append('footprint.rs: a static item is not bound by a raw pointer to the static')
    if chk.count('footprint.statics()') != 1 or rep.count('footprint.statics()') != 1:
        errors.append('the contract macros bind the static items other than once in the proof and '
                      'once in the stub')
    if 'let own_value = flags & (1 | 64) == 0;' not in ca_code:
        errors.append('check_aliasing.rs: a static or field source may count as a protected argument')
    ot = one(ca, 'operand_tag', errors, 'check_aliasing.rs')
    if ot is not None and not in_order(ot, [
            'match operand { Operand::Copy(place) | Operand::Move(place) => {',
            'Operand::Constant(_) => TagValue::Const(ROOT_TAG), Operand::RuntimeChecks(_) => '
            'TagValue::Const(UNKNOWN_TAG), }']):
        errors.append('check_aliasing.rs: a constant pointer does not have the root tag')
    sa = one(ca, 'statement_actions', errors, 'check_aliasing.rs')
    if sa is not None and not in_order(sa, [
            'let mut new_tag = None;', 'Rvalue::ThreadLocalRef(_) => {}',
            'let value = new_tag.unwrap_or(TagValue::Const(UNKNOWN_TAG)); actions.push(Action::SetTag '
            '{ tag_local, value });']):
        errors.append('check_aliasing.rs: the address of a thread-local does not have the unknown tag')
    m = ca_code.find('if let Some(window) = self.fp.stub_args {')
    place = ca_code[m:close_of(ca_code, ca_code.find('{', m)) + 1] if m >= 0 else ''
    args = [a.start() for a in re.finditer(r'Action::FpArg \{', place)]
    if not in_order(place, ['self.insert(body, Action::FpArgsBegin, &mut source, '
                            'InsertPosition::Before);',
                            'let exempt = if window_ptrs == 1 { window } else { 0 }; '
                            'for local in 1..=body.arg_count() {',
                            'self.insert(body, Action::FpArgsEnd { window }, &mut source, '
                            'InsertPosition::Before); }']) or not args or \
            place.count('for local in') != 1 or \
            any(a > place.find('Action::FpArgsEnd') for a in args):
        errors.append('check_aliasing.rs: the placement count takes pointers other than the call\'s '
                      'arguments')

    # 8. The proof's statics.
    gi = fns_of(read(GI))
    ic = one(gi, 'instrument_contracts', errors, 'call_goto_instrument.rs')
    if ic is not None and (not in_order(ic, [
            'if !is_loop_contracts_enabled && harness.contract.is_none() { return Ok(()); }',
            'let mut args: Vec<OsString> = vec!["--dfcc".into(), (&harness.mangled_name).into(), '
            '"--no-malloc-may-fail".into()];',
            'if harness.contract.is_none() { for state in &harness.checks_state { '
            'args.push("--nondet-static-exclude".into()); args.push(state.as_str().into()); } }',
            'if let Some(assigns) = harness.contract.as_ref() { args.push("--enforce-contract".into()); '
            'args.push(assigns.contracted_function_name.as_str().into()); for state in '
            '&assigns.checks_state { args.push("--nondet-static-exclude".into()); '
            'args.push(state.as_str().into()); } }']) or ic.count('"--nondet-static') != 2
            or 'nondet-static"' in ic or 'nondet_static' in ic):
        errors.append('call_goto_instrument.rs: a contract harness is instrumented without --dfcc, or '
                      'with a static excluded from its havoc other than the checks\' state')
    im = one(gi, 'instrument_model', errors, 'call_goto_instrument.rs')
    if im is not None and 'self.instrument_contracts(harness, is_loop_contracts_enabled, output)?;' \
            not in im:
        errors.append('call_goto_instrument.rs: a harness\'s model is not instrumented for contracts')
    ct = fns_of(read(CON))
    fcs = one(ct, 'find_checks_state', errors, 'contract.rs')
    # The checks' state, and the alarm label (`__CPROVER_kani_aliasing_alarm_label`), whose value
    # only chooses a report's message (a value no report names keeps the unlabeled one).
    if fcs is not None and 'matches!( marker.as_str(), "KaniAliasingState" | "KaniAliasingCallState" | ' \
            '"KaniAliasingWatchedState" | "KaniAliasingAlarmLabel" )' not in fcs:
        errors.append('contract.rs: find_checks_state excludes statics other than the aliasing '
                      'checks\' state from the havoc')
    op = code(clean(read(OP)))
    if '(is_definitely_const || alloc.mutability == Mutability::Not) && !has_interior_mutabity,' \
            not in op:
        errors.append('operand.rs: a static with interior mutability, or a mutable one, may be a '
                      'constant')
    if 'is_interior_mut(self.tcx, def.ty()), false, );' not in code(clean(read(SV))):
        errors.append('static_var.rs: a static is codegened without its interior mutability')
    enter = one(fp, 'watched_fp_enter', errors, 'aliasing_footprint.rs')
    if enter is not None and not in_order(enter, [
            'if f.depth != 0 { f.depth = core::intrinsics::wrapping_add(f.depth, 1); return 2; }',
            'if f.ungated { super::mem::havoc_statics(); } aliasing_forget_all();',
            'f.pre = watched_m::watched_copy(s);']):
        errors.append('aliasing_footprint.rs: the statics are not havocked at the proof\'s top-level '
                      'call, after the harness and before the stored bits are forgotten')
    callers = sorted({n for rel in [FP, WA, os.path.join('library', 'kani_core', 'src', 'aliasing.rs'),
                                    os.path.join('library', 'kani_core', 'src', 'lib.rs'), MEM]
                      for n, bs in fns_of(read(rel)).items() for b in bs if 'havoc_statics()' in b})
    if callers != ['watched_fp_enter']:
        errors.append(f'kani_core: havoc_statics is called by {callers}')
    mem = fns_of(read(MEM))
    if 'pub const HAVOC_STATICS_FN: &str = "__VERIFIER_kani_havoc_statics";' not in code(clean(read(HK))):
        errors.append('hooks.rs: the havoc of the statics is a function that --dfcc instruments, '
                      'whose writes it would check against the contract\'s write set')
    hs = one(mem, 'havoc_statics', errors, 'mem.rs')
    if hs is not None and hs != '{ kani_intrinsic() }' or \
            '#[kanitool::fn_marker = "HavocStaticsHook"] #[inline(never)] pub(crate) fn havoc_statics()' \
            not in code(clean(read(MEM))):
        errors.append('mem.rs: havoc_statics is not the hook')
    hk_text = read(HK)
    hk = fns_of(hk_text)
    hk_code = code(clean(hk_text))
    if '(KaniHook::HavocStatics, Rc::new(HavocStatics)),' not in hk_code or \
            'let function = gcx.declare_havoc_statics_fn(loc); Stmt::block( vec![function.call(vec![])' \
            '.as_stmt(loc), Stmt::goto(bb_label(target), loc)], loc, )' not in hk_code or \
            hk_code.count('declare_havoc_statics_fn(') != 2:
        errors.append('hooks.rs: the hook does not call the generated havoc, or something else does')
    gen = one(hk, 'codegen_havoc_statics_fn', errors, 'hooks.rs')
    if gen is not None and not in_order(gen, [
            '.filter(|(name, sym)| { sym.is_static_lifetime && !sym.is_type && !sym.is_macro && '
            '!sym.is_parameter && !sym.typ.is_code() && !sym.is_static_const && '
            '!name.starts_with("__CPROVER") && !excluded.contains(*name) })',
            'if self.havoc_writable(&typ) { let var = Expr::symbol_expression(name, '
            'typ.clone()).with_location(loc); var.assign(Expr::nondet(typ), loc) } else { '
            'self.codegen_assert_assume_false( PropertyClass::UnsupportedConstruct,',
            'stmts.push(self.codegen_assert( Expr::bool_false(), PropertyClass::AliasingFootprintCover, '
            'kani_metadata::FOOTPRINT_PROOF_STATIC_HAVOC_COVER, loc, ));']):
        errors.append('hooks.rs: the havoc of the statics leaves out a static the program may write, '
                      'skips one it cannot write, or reaches no cover')
    hw = one(hk, 'havoc_writable', errors, 'hooks.rs')
    if hw is not None and hw != (
            '{ match typ.unwrap_typedef() { Type::Empty | Type::IncompleteStruct { .. } | '
            'Type::IncompleteUnion { .. } | Type::FlexibleArray { .. } => false, tagged @ '
            '(Type::StructTag(_) | Type::UnionTag(_)) => tagged .type_name() .and_then(|name| '
            'self.symbol_table.lookup(name)) .is_some_and(|def| { !matches!(def.typ, '
            'Type::IncompleteStruct { .. } | Type::IncompleteUnion { .. }) }), _ => true, } }'):
        errors.append('hooks.rs: havoc_writable takes an empty or incomplete type as writable')
    css = one(hk, 'checks_state_statics', errors, 'hooks.rs')
    m = re.search(r'pub const CHECKS_STATE_MARKERS: \[&str; (\d+)\] = \[(.*?)\];', hk_text, re.S)
    if css is None or m is None or re.findall(r'"(\w+)"', m.group(2)) != [
            'KaniAliasingState', 'KaniAliasingCallState', 'KaniAliasingWatchedState',
            'KaniMemoryInitializationState', 'KaniUntypedWriteState'] or \
            'let marker = attributes::fn_marker(*def)?; CHECKS_STATE_MARKERS .contains(&marker.as_str()) ' \
            '.then(|| Instance::from(*def).mangled_name().into())' not in css:
        errors.append('hooks.rs: the havoc leaves out statics other than the checks\' state, or '
                      'matches them by name')
    if 'gcx.codegen_inert_object_fn(); let checks_state = gcx.checks_state_statics(&items); ' \
            'let reserved = gcx.reserved_name_statics(&items); ' \
            'gcx.codegen_havoc_statics_fn(&checks_state, &reserved);' not in code(clean(read(CI))):
        errors.append('compiler_interface.rs: the havoc of the statics is not generated after the '
                      'harness')
    rn = code(clean(read(RN)))
    covered_closures = [
        'record.status == VerificationStatus::Success && !record.should_panic && '
        'record.static_havoc && record.below_one.contains(&instance) && '
        'record.generated.contains_key(&instance)',
        'record.status == VerificationStatus::Success && !record.should_panic && '
        'record.static_havoc && record.below_one.contains(&instance) && '
        'record.placed.get(&instance).is_some_and(|n| *n >= size)']
    if 'static_havoc: footprint_cover_satisfied( &result.result, ' \
            'kani_metadata::FOOTPRINT_PROOF_STATIC_HAVOC_COVER, ),' not in rn or \
            any(c not in rn for c in covered_closures):
        errors.append('harness_runner.rs: the record counts a proof whose havoc of the statics did '
                      'not run')

    # 9. The keeps' bound and the exclusions that stay.
    bo = one(fp, 'watched_fp_kept_below_one', errors, 'aliasing_footprint.rs')
    if bo is not None and bo != '{ wfp!().pk_below_w >= 2 }':
        errors.append('aliasing_footprint.rs: watched_fp_kept_below_one does not report two or more '
                      'kept borrows below a node the body created')
    if kc is not None and (not in_order(kc, [
            'let ok = if keeps {', 'let (passes, cell_below_w, below_w) = watched_m::watched_fp_keep_verdict(',
            'if below_w { f.pk_below_w = core::intrinsics::saturating_add(f.pk_below_w, 1); } passes } else {'])
            or kc.count('pk_below_w') != 2):
        errors.append('aliasing_footprint.rs: the count of keeps below a node the body created grows '
                      'other than for a new borrow the verdict puts there')
    ke = one(fp, 'watched_fp_keeps_end', errors, 'aliasing_footprint.rs')
    if ke is not None and 'if (f.pk_below_w >= 2) & watched_m::watched_fp_w_reserved_im(wfp_m!()) { ' \
            'super::unsupported(' not in ke:
        errors.append('aliasing_footprint.rs: the keeps\' end no longer fails closed for two keeps '
                      'below an interior-mutable Reserved node')
    m = ca_code.find('Action::FpProofReturned => {')
    ret = ca_code[m:close_of(ca_code, ca_code.find('{', m)) + 1] if m >= 0 else ''
    if not in_order(ret, [
            'let top = body.insert_binary_op(BinOp::Eq, status, one, source, position);',
            'let below_model = self.model(KaniModel::WatchedFpKeptBelowOne, vec![]); let below = '
            'body.new_local(Ty::bool_ty(), span, Mutability::Not); body.insert_call(&below_model, '
            'source, position, vec![], Place::from(below)); let below = body.insert_binary_op( '
            'BinOp::BitAnd, Operand::Copy(Place::from(below)), Operand::Copy(Place::from(top)), '
            'source, position, ); self.insert_cover( body, Operand::Copy(Place::from(below)), '
            '&format!("{}{id}", kani_metadata::FOOTPRINT_PROOF_KEPT_BELOW_ONE_COVER_PREFIX), source, '
            'position, );']):
        errors.append('check_aliasing.rs: the proof\'s return does not cover two keeps below a node '
                      'the body created')
    if 'below_one: footprint_covers_never_satisfied( &result.result, ' \
            'kani_metadata::FOOTPRINT_PROOF_KEPT_BELOW_ONE_COVER_PREFIX, ),' not in rn or \
            rn.count('&& record.static_havoc && record.below_one.contains(&instance) &&') != 2:
        errors.append('harness_runner.rs: the record counts an instantiation whose proof may keep two '
                      'borrows below a node the body created')
    lb = one(fp, 'watched_fp_loop_begin', errors, 'aliasing_footprint.rs')
    if lb is not None and 'if f.ungated & f.stubbed { super::unsupported(MSG_FP_LOOP_UNGATED); }' not in lb:
        errors.append('aliasing_footprint.rs: a loop head after a stub does not fail closed in the '
                      'ungated mode')
    if not in_order(ca_code, ['&& stub.havoc_complete && !stub.clause_assumes && !stub.owner_recursive;',
                              'let excluded = marked | if stub.owner_recursive { FP_EXCLUDE_RECURSIVE } '
                              'else { 0 };']):
        errors.append('check_aliasing.rs: a stub whose function may recurse passes the gate')

    # 201. Static sources and the extent check.
    if ca_code.count('static_source: flags & 1 != 0,') != 1 or 'static_source' in ca_code.replace(
            'static_source: flags & 1 != 0,', '').replace('static_source: bool,', '').replace(
            'source: source_id, generated, static_source, } => {', '').replace(
            'bool_operand(!static_source, span), ];', '').replace(
            # The kinds of a stub's lifted items (rule 210, pinned whole by rule 206).
            'Action::FpItem { static_source, unit, .. } => { (if *static_source { 1 } else { 0 })', ''):
        errors.append('check_aliasing.rs: the static flag of a footprint item is not bit 0 of its '
                      'flags, or is read elsewhere')
    m = ca_code.find('let extent = self.model(KaniModel::WatchedFpExtentItem, vec![pointee]);')
    ext = ca_code[m:ca_code.find('];', m) + 2] if m >= 0 else ''
    if not ext.endswith('body.new_uint_operand(align as u128, UintTy::Usize, span), '
                        'bool_operand(!static_source, span), ];') or \
            ca_code.count('KaniModel::WatchedFpExtentItem') != 1:
        errors.append('check_aliasing.rs: the extent check does not count every item but those of '
                      'a static source')
    ei = one(fp, 'watched_fp_extent_item', errors, 'aliasing_footprint.rs')
    if ei is not None and (not ei.startswith(
            '{ if wfp_calls!(spec) != 0 { return; } super::safety_check_no_assume(fp_range_in(ptr, '
            'lo, hi, elem, unit), MSG_FP_RANGE_OUTSIDE); if !counted { return; } let f = wfp!();')
            or re.findall(r'\bcounted\b', ei) != ['counted']):
        errors.append('aliasing_footprint.rs: the extent check skips an item before checking that '
                      'its range lies inside its source\'s allocation, or skips other items')
    # 202. The release of a `frees` argument and the clause walk.
    sce = one(ca, 'stub_clause_effects', errors, 'check_aliasing.rs')
    if sce is not None and (not in_order(sce, [
            'let ty = fn_args.0.first().and_then(|arg| arg.ty()).copied(); let span = '
            'block.terminator.source_info.span; if root && from_kani_macros(tcx, span) && '
            'is_frees_release(tcx, def, ty) { continue; } match KaniFunction::try_from(def) {'])):
        errors.append('check_aliasing.rs: the clause walk skips the release of a `frees` argument '
                      'outside the replacement or where the contract macros did not write it')
    # The havoc of a `stores` place (a target of thin raw pointers, `write_any_raw`) is the
    # replacement's own value havoc, as `AnyRaw` is for a result and as rule 15 counts it
    # (`stub_havoc_complete`): skipped only in the replacement, where the contract macros wrote it.
    if sce is not None and sce.count('Ok(KaniFunction::Model(KaniModel::WriteAnyRaw)) => { if root && '
                                     'from_kani_macros(tcx, span) { continue; } return true; }') != 1 \
            or sce is not None and sce.count('KaniModel::WriteAnyRaw') != 1:
        errors.append('check_aliasing.rs: the clause walk skips a havoc of raw pointers outside the '
                      'replacement or where the contract macros did not write it')
    ifr = one(ca, 'is_frees_release', errors, 'check_aliasing.rs')
    if ifr is not None and ifr != (
            '{ let Some(ty) = ty else { return false }; if !matches!(def.name().as_str(), '
            '"core::mem::drop" | "std::mem::drop") { return false; } let kind = ty.kind(); let '
            'Some(RigidTy::Adt(adt, args)) = kind.rigid() else { return false }; if !adt.is_box() { '
            'return false; } let Some(pointee) = args.0.first().and_then(|arg| arg.ty()) else { '
            'return false }; let internal = rustc_internal::internal(tcx, ty); let pointee = '
            'rustc_internal::internal(tcx, *pointee); let env = TypingEnv::fully_monomorphized(); '
            'internal.is_box_global(tcx) && pointee.is_sized(tcx, env) && '
            '!pointee.needs_drop(tcx, env) }'):
        errors.append('check_aliasing.rs: is_frees_release accepts a call other than the drop of a '
                      '`Box` of the global allocator whose pointee is sized and needs no drop')
    if ca_code.count('is_frees_release(') != 2:
        errors.append('check_aliasing.rs: is_frees_release is used outside the clause walk')
    # The release's drop glue ends in `__rust_dealloc`, Kani's C model (`kani_lib.c`): its only
    # assumptions are those of `__KANI_assert`, each after the assertion of the same condition (a
    # failure is reported, then the execution cut), and then CBMC's `free`.
    kl = clean(read(KL))
    m = re.search(r'void __rust_dealloc\(uint8_t \*ptr, size_t size, size_t align\)\s*\{', kl)
    dealloc = code(kl[m.end() - 1:close_of(kl, m.end() - 1) + 1]) if m else ''
    if dealloc != ('{ __KANI_assert(__KANI_is_nonzero_power_of_two(align), "Alignment is power of two"); '
                   '__KANI_assert(__CPROVER_OBJECT_SIZE(ptr) == size, "rust_dealloc must be called on an '
                   'object whose allocated size matches its layout"); free(ptr); }'):
        errors.append('kani_lib.c: __rust_dealloc does more than two checks of __KANI_assert and free')
    m = re.search(r'#define __KANI_assert\(cond, msg\)((?:[^\n]*\\\n)*[^\n]*)', kl)
    macro = code(m.group(1).replace('\\\n', ' ')) if m else ''
    if macro != ('do { __CPROVER_bool __KANI_temp = (cond); __CPROVER_assert(__KANI_temp, msg); '
                 '__CPROVER_assume(__KANI_temp); } while (0)'):
        errors.append('kani_lib.c: __KANI_assert assumes its condition other than after asserting it')
    # 203. The bytes of the havoc of the statics.
    gen = one(hk, 'codegen_havoc_statics_fn', errors, 'hooks.rs')
    if gen is not None and not in_order(gen, [
            'let targets: Vec<(InternedString, Type)> = self .symbol_table .iter() .filter(|(name, '
            'sym)| { sym.is_static_lifetime && !sym.is_type && !sym.is_macro && !sym.is_parameter && '
            '!sym.typ.is_code() && !sym.is_static_const && !name.starts_with("__CPROVER") && '
            '!excluded.contains(*name) }) .map(|(name, sym)| (*name, sym.typ.clone())) .collect(); '
            'let mut stmts: Vec<Stmt> = targets .into_iter() .map(|(name, typ)| { if '
            'self.havoc_writable(&typ) { let var = Expr::symbol_expression(name, '
            'typ.clone()).with_location(loc); var.assign(Expr::nondet(typ), loc) } else {',
            '.collect(); for name in reserved { stmts.push(self.codegen_assert_assume_false( '
            'PropertyClass::UnsupportedConstruct, &format!( "Kani\'s aliasing checks cannot check '
            'this proof of a footprint: the static \\ `{name}` is exported under a name the verifier '
            'reserves (`__CPROVER`), which \\ no havoc of the statics gives the values a caller may '
            'leave in it" ), loc, )); } stmts.push(self.codegen_assert( Expr::bool_false(), '
            'PropertyClass::AliasingFootprintCover, kani_metadata::FOOTPRINT_PROOF_STATIC_HAVOC_COVER, '
            'loc, )); self.symbol_table .update_fn_declaration_with_definition(HAVOC_STATICS_FN, '
            'Stmt::block(stmts, loc)); }']):
        errors.append('hooks.rs: the havoc of the statics leaves out part of the filtered symbol '
                      'table, writes other than a nondeterministic value of each static\'s own type, '
                      'or constrains the new bytes before its cover')

    # 206. Whole pins: the short library and lowering functions the hypotheses of their stub theorems rest on,
    # each pinned whole (a hash of its body without comments, whitespace normalized), so that an
    # early return, a changed value or an ignored result between pinned fragments fails a check.
    # After a reviewed change, `check_item_kind_sites.py <root> --print-pins` prints the new hashes.
    # The units are found by a parse, one definition each, with their attributes and signatures;
    # their files have no `cfg` attribute but the known ones and no raw function names, and each
    # pinned model's marker names one item of the library (`hygiene`).
    hygiene(root, errors)
    for unit, text in whole_units(root, errors).items():
        want = WHOLE_PINS.get(unit)
        got = hashlib.sha256(text.encode()).hexdigest()[:16]
        if PRINT_PINS:
            print(f'    {unit!r}: {got!r},')
        elif want != got:
            errors.append(f'{unit[0]}: `{unit[1]}` changed (pinned whole, rule 206): review it '
                          f'against its hypothesis, then update its pin')
    # 207. The gate's message names every kind of footprint item the exclusion list may hold, from
    # the one table of its names.
    if len(re.findall(r'\bconst FP_EXCLUSIONS\b', ca_code)) != 1:
        errors.append('check_aliasing.rs: the table of the exclusion list\'s names is not defined once')
    m = re.search(r'const FP_EXCLUSIONS: \[\(u16, &str\); 7\] = \[(.*?)\];', ca_code, re.S)
    if m is None or not in_order(m.group(1), [
            '(1, "a static source")', '(2, "a `frees` item")', '(4, "keeps (`returns`, `stores`)")',
            '(16, "a `same(src)` keep")', '(32, "a `same(ret...)` keep")']):
        errors.append('check_aliasing.rs: the gate\'s message does not name a kind of footprint item')

    # 208. The combinations, an allowlist: one class leaves the exclusion list (static sources,
    # `frees` items, keeps of any kind), and so do the two pairs a theorem covers, a static source
    # with keeps none of which is `same(ret...)` (`theorem_stub_sound_k_r`) and a static source with
    # `frees` (`theorem_stub_sound_d_r`). Every other footprint with items of two classes or more
    # stays on it, with every kind it has as the reasons, and the gate's message names them as a
    # combination: keeps with `frees`, `same(ret...)` with a static source or `frees`, any triple.
    ue = one(fpm, 'ungated_exclusions', errors, 'footprint.rs')
    if ue is None or not in_order(ue, [
            '{ fn walk(items: &[FpItem]) -> u8 { items.iter().fold(0, |kinds, item| { kinds | match '
            'item { FpItem::Access { .. } => 0, FpItem::Free { .. } => EXCLUDE_FREES, FpItem::Cond '
            '{ then, els, .. } => walk(then) | walk(els), FpItem::Keep { kept, .. } => { '
            'EXCLUDE_KEEP | match kept {',
            '} } }) } let kinds = walk(&self.items) | if self.statics.is_empty() { 0 } else { '
            'EXCLUDE_STATIC }; let classes = [EXCLUDE_STATIC, EXCLUDE_FREES, EXCLUDE_KEEP]; let '
            'count = classes.iter().filter(|class| kinds & **class != 0).count(); let covered_pair '
            '= count == 2 && kinds & EXCLUDE_STATIC != 0 && kinds & EXCLUDE_SAME_RET == 0; if count '
            '< 2 || covered_pair { 0 } else { kinds } }']):
        errors.append('footprint.rs: a footprint that combines a static source, a `frees` item or a '
                      'keep with another of them leaves the exclusion list outside the allowlist of '
                      'the pairs a theorem covers, or loses a kind')
    # The bits and the marks, each defined once in the code (comments blanked: an old line kept in
    # a comment is not code; a `cfg` twin fails rule 206's hygiene).
    fpm_code = code(clean(fpm_text))
    for name, value in [('EXCLUDE_STATIC', '1'), ('EXCLUDE_FREES', '2'), ('EXCLUDE_KEEP', '4'),
                        ('EXCLUDE_SAME_SRC', '16'), ('EXCLUDE_SAME_RET', '32'), ('MARK_GATE', '5'),
                        ('MARK_GATE_EXCLUDED', '0x80')]:
        values = re.findall(rf'\bconst {name}\s*:\s*u8\s*=\s*([^;]*);', fpm_code)
        if values != [value]:
            errors.append(f'footprint.rs: `{name}` is defined as {values}, not once as {value}')
    # The places that consume the mark: `mark()` and the extraction and lowering arms are pinned
    # whole by rule 206; the stub's end mark is `gate_mark()`'s, as the only mark of the stub that
    # depends on the footprint, and nothing else builds an `Action::FpMark`.
    rep_code = code(clean(read(REP)))
    if (rep_code.count('let end = mark(footprint.gate_mark());') != 1
            or len(re.findall(r'\bmark\(', rep_code)) != 3
            or len(re.findall(r'\bgate_mark\(', rep_code)) != 1
            or len(re.findall(r'\bgate_mark\(', fpm_code)) != 1):
        errors.append('replace.rs: the stub does not end with the mark of its footprint\'s gate, or '
                      'another mark depends on it')
    if len(re.findall(r'Action::FpMark\s*\{', ca_code)) != 2:
        errors.append('check_aliasing.rs: an `Action::FpMark` is built outside the extraction of the '
                      'footprint\'s marks')
    if one(fpm, 'gate_mark', errors, 'footprint.rs') != (
            '{ match self.ungated_exclusions() { 0 => MARK_GATE, reasons => MARK_GATE_EXCLUDED | '
            'reasons, } }'):
        errors.append('footprint.rs: the gate mark drops the reasons of the exclusion list')
    em = one(ca, 'fp_excluded_gate_msg', errors, 'check_aliasing.rs')
    if em is None or ('let classes = [1, 2, 4 | 8 | 16 | 32].iter().filter(|class| reasons & '
                      '**class != 0).count(); let list = if classes >= 2 { format!("{list} '
                      'together") } else { list };') not in em:
        errors.append('check_aliasing.rs: the gate\'s message does not name a combination as one')

    # 209. The sources the compiler builds are the ones the checks read (`built_sources`); the
    # provenance check runs from one place (`after_analysis`, pinned whole by rule 206); and the
    # macros have one `mark`, so no import can bring in another.
    built_sources(root, errors)
    if counts(root, os.path.join('kani-compiler', 'src'), r'\bcheck_kanitool_provenance\(') != {AT: 1, KC: 1}:
        errors.append('the provenance check of Kani\'s attributes is defined or called elsewhere (rule 209)')
    if counts(root, os.path.join('library', 'kani_macros', 'src'), r'\bfn\s+(?:r#)?mark\b') != {FPM: 1}:
        errors.append('kani_macros: `fn mark` is defined other than once, in footprint.rs (rule 209)')

    # 205. Statics under the verifier's names.
    rns = one(hk, 'reserved_name_statics', errors, 'hooks.rs')
    if rns is not None and rns != (
            '{ let local = items.iter().filter_map(|item| match item { MonoItem::Static(def) => '
            'Some(Instance::from(*def)), _ => None, }); local '
            '.chain(self.static_instances.values().copied()) .filter(|instance| { let internal = '
            'rustc_internal::internal(self.tcx, instance.def.def_id()); '
            'instance.mangled_name().starts_with("__CPROVER") && !attributes::kani_defined(self.tcx, '
            'internal) }) .map(|instance| instance.mangled_name().into()) '
            '.collect::<BTreeSet<InternedString>>() .into_iter() .collect() }'):
        errors.append('hooks.rs: reserved_name_statics leaves out a static the program names with a '
                      'prefix the verifier reserves, or tells Kani\'s own statics by their names')
    ip = one(fns_of(read(OP)), 'codegen_instance_pointer', errors, 'operand.rs')
    if ip is not None and not ip.startswith(
            '{ self.static_instances.insert(instance.mangled_name().into(), instance); let sym = '
            'self.ensure(instance.mangled_name(), |ctx, name| {'):
        errors.append('operand.rs: a static\'s symbol is made without recording where it comes from')
    # The record of where static symbols come from, over the whole compiler: declared and made in
    # the context, written where a static's symbol is made, read by `reserved_name_statics`; and
    # the places that make symbols of statics (`codegen_static_pointer` and
    # `codegen_thread_local_pointer` lead to `codegen_instance_pointer`, pinned whole by rule 206).
    cc = os.path.join('kani-compiler', 'src')
    ctx = os.path.join(cc, 'codegen_cprover_gotoc', 'context', 'goto_ctx.rs')
    st = os.path.join(cc, 'codegen_cprover_gotoc', 'codegen', 'statement.rs')
    if counts(root, cc, r'\bstatic_instances\b') != {OP: 1, ctx: 2, HK: 1}:
        errors.append('the record of where static symbols come from is written or read elsewhere')
    if (counts(root, cc, r'Symbol::static_variable\(') != {OP: 1, ctx: 1}
            or counts(root, cc, r'\bensure_global_var\(') != {OP: 1, ctx: 1, HK: 1, SV: 1, st: 1}):
        errors.append('a static\'s symbol is made in a place the record of statics does not know')
    # 204. The keeps' bound's message.
    if not in_order(rn, [
            'if !covered { let below = harness.footprint_proofs.iter().any(|proof| {',
            '}); if below { below_more.push(text.clone()); } uncovered.push(text); } }',
            'if !covered { let below = harness.footprint_proofs.iter().any(|proof| {',
            '}); if below { below_more.push(format!("{text} ({size} bytes)")); } '
            'ungenerated.push(format!("{text} ({size} bytes)")); } }',
            'if !unproved.is_empty() || !panicking.is_empty() || !uncovered.is_empty() || '
            '!ungenerated.is_empty() || weakened.is_some() || user_stubbed { result.status = '
            'VerificationStatus::Failure;',
            'ungenerated.retain(|text| !below_more.contains(text)); uncovered.retain(|text| '
            '!below_more.contains(text));']) or rn.count('.retain(') != 2:
        errors.append('harness_runner.rs: an instantiation that only the keeps\' bound gates is '
                      'not uncovered for the verdict, or leaves the lists before it')

    # 210. The lifted items with loops, `kani::alias` predicates and recursion (the functions and
    # the check are pinned whole by rule 206).
    for const in ['const FP_COMBINED_LOOP: u8 = 1;', 'const FP_COMBINED_ALIAS: u8 = 2;',
                  'const FP_COMBINED_RECURSION: u8 = 4;', 'const FP_COMBINED_UNKNOWN: u8 = 8;',
                  'const MAX_COMBINED_SCAN_BODIES: usize = 4096;', 'const FP_ITEM_UNIT_FREE: u8 = 4;',
                  'const FP_KEEP_KIND_SAME_SRC: u8 = 2;', 'const FP_KEEP_KIND_SAME_RET: u8 = 3;']:
        if ca_code.count(const) != 1 or ca_code.count(const.split(':')[0] + ':') != 1:
            errors.append(f'check_aliasing.rs: `{const}` is not defined once (rule 210)')
    if ca_code.count(
            'const FP_COMBINED_NAMES: [(u8, &str); 4] = [ (FP_COMBINED_LOOP, "a loop with a contract"), '
            '(FP_COMBINED_ALIAS, "a `kani::alias` predicate"), (FP_COMBINED_RECURSION, "recursion"), '
            '(FP_COMBINED_UNKNOWN, "a call that the checks cannot follow, such as one through a '
            'pointer"), ];') != 1:
        errors.append('check_aliasing.rs: the names of the combinations\' parts are not the reviewed '
                      'ones (rule 210)')
    if 'const FP_UNIT_FREE: u8 = 4;' not in code(clean(read(FP))) or not all(
            k in code(clean(fpm_text)) for k in ['const KIND_SAME_SRC: u8 = 2;',
                                                 'const KIND_SAME_RET: u8 = 3;']):
        errors.append('the unit of a `frees` item or the kinds of a keep are not the values the '
                      'lifted kinds match (rule 210)')
    if not in_order(ca_code, ['struct FpStub {', 'alarm_label: u8, lifted_kinds: u16, '
                              'owner_combined: u8, }']) or ca_code.count(
            'lifted_kinds: 0, owner_combined: fp_owner_instance(tcx, owner, instance) '
            '.map_or(FP_COMBINED_UNKNOWN, |owner| fp_combined_features(tcx, owner)), });') != 1:
        errors.append('check_aliasing.rs: a stub\'s lifted kinds or its function\'s combined parts '
                      'do not start as the gate\'s check of the combinations needs (rule 210)')
    if not in_order(ca_code, [
            'if let Some(stub) = self.fp.stub.as_mut() { stub.lifted_kinds = fp_lifted_kinds( '
            'work.iter().flat_map(|(_, before, after)| before.iter().chain(after)), ); }',
            'work.sort_by_key(|(source, _, _)| match source {',
            'for (mut source, before, after) in work.into_iter().rev() {']):
        errors.append('check_aliasing.rs: a stub\'s lifted kinds are not set from all of its body\'s '
                      'actions before their insertion (rule 210)')
    # `fp_combined_features` also answers rule 211's question (`fp_call_unresolved`).
    for name, n in [('lifted_kinds', 5), ('owner_combined', 4), ('fp_combination', 2),
                    ('fp_combined_features', 3), ('fp_lifted_kinds', 2), ('fp_combined_gate_msg', 2)]:
        if len(re.findall(r'\b' + name + r'\b', ca_code)) != n:
            errors.append(f'check_aliasing.rs: `{name}` is used other than where the gate\'s check of '
                          'the combinations reads it (rule 210)')

    # 211. Every stub of a function that, or a function it may call, makes a call that the checks
    # cannot follow (through a function pointer, also inside the shims of `<fn(..) as Fn*>`, a
    # `dyn` method or the drop of a trait object, an explicit tail call, a callee that does not
    # resolve, or past the scan's limit:
    # `FP_COMBINED_UNKNOWN` of `fp_combined_features`, pinned whole by rule 206) counts as one of a
    # function that may call itself, so the ungated mode never lifts its gate: the search for
    # recursion adds no edge for such a call, and no proof's harness makes a call through a
    # function pointer that a caller passes.
    if ca_code.count(
            'owner_recursive: fp_owner_instance(tcx, owner, instance).is_none_or(|owner| { '
            'self.reenters(tcx, owner) || fp_call_unresolved(tcx, owner) }),') != 1 \
            or len(re.findall(r'\bfp_call_unresolved\b', ca_code)) != 2:
        errors.append('check_aliasing.rs: a stub of a function that makes a call the checks cannot '
                      'follow does not count as one of a function that may call itself (rule 211)')
    if ca_code.count('( FP_EXCLUDE_RECURSIVE, "recursion or a call that the checks cannot follow '
                     '(through a function pointer or `dyn`)", ), ];') != 1:
        errors.append('check_aliasing.rs: the gate\'s message for recursion does not name the calls '
                      'that the checks cannot follow (rule 211)')
    # 212. A value that holds a function pointer, in a field, an element, a variant or a capture,
    # is one that the gate cannot check (`holds_fn_pointer`, pinned whole by rule 206, read by
    # `value_check`, which `check_count_sites.py` pins whole, its rule 19): no harness can generate a
    # function pointer, so no proof covers the ones that a caller passes, by value or in a pointee
    # the gate checks.
    if ca_code.count('|| holds_fn_pointer(tcx, ty, 0)') != 1 \
            or len(re.findall(r'\bholds_fn_pointer\(tcx, ty, 0\)', ca_code)) != 1:
        errors.append('check_aliasing.rs: the check of a stub\'s values does not take a value that '
                      'holds a function pointer as unknown (rule 212)')

    for e in errors:
        print(e)
    if not errors:
        print('the keep, frees and static sites hold')
    return 1 if errors else 0


if __name__ == '__main__':
    sys.exit(main(next((a for a in sys.argv[1:] if not a.startswith('--')), '.')))
