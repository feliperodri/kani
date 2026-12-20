#!/usr/bin/env python3
"""Check, on the source, that a footprint stub's run never stops without a report (the
script-based test `aliasing_total_sites` runs this).

usage: check_total_sites.py <kani repository root>

The stub soundness theorem needs the stub's events to be total: a replay that may end a run
without a failed check would cut the executions in which the function's body has undefined
behavior. This script checks:
  1. The models that a stub's actions lower to (its start, its placement and extent checks, its
     footprint's events, its gate, its keeps, the escape bit, the havoc of its `modifies` targets)
     and those that forget tags after it, and every library function they call, never assume:
     each way they end a run is a failed check (`unsupported`, `assert`, `safety_check`).
  2. The monitors' own transition functions never assume.
  3. The one assumption of the wrappers that a run reaches after a stub, the stop of a run whose
     exposure slots cannot follow an exposure (`watched_aliasing_expose`), is taken only before
     the first stub: `fp_expose_stop` reads the stub flag, which only the stub's start sets
     (`watched_fp_stub_begin`, the last call of `Action::FpStubStart`'s lowering, which runs
     first in the replacement closure), before any of its events.
  4. Before the first stub, an exposure into the tracked allocation fails the gate closed: the
     wrapper records it before it may stop the run (`fp_expose_check`, `exposed_before_stub`),
     and the gate's fragment requires that none was recorded.
Exit status 0 when every check holds."""
import os, re, sys

LIBRARY = ['aliasing.rs', 'aliasing_footprint.rs', 'aliasing_footprint_monitor.rs',
           'aliasing_watched.rs', 'aliasing_watched_monitor.rs', 'aliasing_watched_monitor_k.rs',
           'aliasing_watched_monitor_m.rs', 'lib.rs', 'mem.rs']
MONITORS = ['aliasing_footprint_monitor.rs', 'aliasing_watched_monitor.rs',
            'aliasing_watched_monitor_k.rs', 'aliasing_watched_monitor_m.rs']
# The models of a stub's actions and of forgetting, by their markers.
ROOTS = [
    'WatchedFpAlarmStubModel', 'WatchedFpStubBeginModel', 'AliasingReplacedCallModel',
    'WatchedFpDepthModel',
    'WatchedFpArgsBeginModel', 'WatchedFpArgModel', 'WatchedFpArgUnknownModel',
    'WatchedFpArgsEndModel', 'WatchedFpExtentBeginModel', 'WatchedFpExtentArgModel',
    'WatchedFpExtentItemModel', 'WatchedFpExtentEndModel', 'WatchedFpEventModel',
    'WatchedFpPlaceModel', 'WatchedFpPlaceEndModel', 'WatchedFpGateOkModel',
    'WatchedFpGateGlobalOkModel', 'WatchedFpGateEscapeOkModel', 'WatchedFpArgWordModel',
    'WatchedFpHavocModel', 'WatchedFpKeepsBeginModel',
    'WatchedFpKeepSrcModel', 'WatchedFpKeepWhereModel', 'WatchedFpKeptModel', 'WatchedFpKeepModel',
    'WatchedFpKeepCheckModel', 'WatchedFpKeepsEndModel', 'WatchedFpKeepsDoneModel',
    'WatchedFpEscapeModel', 'WatchedFpEscapeUnknownModel', 'WatchedFpEscapeIdataModel',
    'WatchedFpEscapeKeepModel', 'WatchedFpEscapeAtCallModel', 'WatchedFpEscapeRestoreModel',
    'WriteAnySliceModel', 'WriteAnySlimModel', 'WriteAnyRawModel', 'WriteAnyStrModel',
    'AliasingForgetTagsModel', 'AliasingForgetAllModel',
]

def functions(text):
    """(name, body) of every `fn` in `text`, by brace matching (comments and strings skipped)."""
    out = []
    for m in re.finditer(r'\bfn\s+([A-Za-z_][A-Za-z0-9_]*)', text):
        i = text.find('{', m.end())
        semi = text.find(';', m.end())
        if i < 0 or (0 <= semi < i):
            continue
        depth, j = 0, i
        while j < len(text):
            c = text[j]
            if text.startswith('//', j):
                j = text.find('\n', j)
                if j < 0:
                    break
                continue
            if c == '"':
                j += 1
                while j < len(text) and text[j] != '"':
                    j += 2 if text[j] == '\\' else 1
            elif c == '{':
                depth += 1
            elif c == '}':
                depth -= 1
                if depth == 0:
                    break
            j += 1
        out.append((m.group(1), text[i:j + 1], m.start()))
    return out

def code(body):
    """The body without comments, with whitespace collapsed."""
    return re.sub(r'\s+', ' ', re.sub(r'//[^\n]*', '', body))

def assumes(body):
    """The calls of `assume` in `body` (not `safety_check_no_assume`, not a definition)."""
    return re.findall(r'(?<![A-Za-z_])(?:super::|kani::)?assume\(', code(body))

def main(root):
    errors = []
    src = os.path.join(root, 'library', 'kani_core', 'src')
    texts = {f: open(os.path.join(src, f)).read() for f in LIBRARY}
    fns = {}
    markers = {}
    for f, text in texts.items():
        for name, body, _ in functions(text):
            fns.setdefault(name, []).append((f, body))
        # A marker names the function that the next `fn` defines.
        for marker in re.finditer(r'#\[kanitool::fn_marker = "([A-Za-z]+)"\]', text):
            fn = re.search(r'\bfn\s+([A-Za-z_][A-Za-z0-9_]*)', text[marker.end():])
            if fn:
                markers.setdefault(marker.group(1), fn.group(1))
    # 1. the closure of the stub's models
    work = []
    for marker in ROOTS:
        if marker not in markers:
            errors.append(f'no function has the marker {marker}')
        else:
            work.append(markers[marker])
    seen = set()
    while work:
        name = work.pop()
        if name in seen or name not in fns:
            continue
        seen.add(name)
        for f, body in fns[name]:
            if name == 'assume':
                continue
            if assumes(body):
                errors.append(f'{f}: {name}, on a stub\'s path, assumes')
            for callee in re.findall(r'\b([a-z_][a-z0-9_]*)\s*(?:::<[^>]*>)?\(', code(body)):
                if callee in fns and callee not in seen and callee not in ('assume',):
                    work.append(callee)
    # 2. the monitors' transition functions
    for f in MONITORS:
        for name, body, _ in functions(texts[f]):
            if assumes(body):
                errors.append(f'{f}: the monitor function {name} assumes')
    # 3. the stop at an exposure
    expose = [b for f, b in fns.get('watched_aliasing_expose', [])]
    if len(expose) != 1:
        errors.append('aliasing_watched.rs: no single watched_aliasing_expose')
    else:
        c = code(expose[0])
        if len(assumes(expose[0])) != 1 or not re.search(
                r'if !go \{ if fp_expose_stop\(\) \{ wrun!\(m, s, \{ s\.many_exposed = true; \}\); '
                r'\} else \{ super::assume\(false\); \} \}', c):
            errors.append('aliasing_watched.rs: watched_aliasing_expose stops a run other than '
                          'where fp_expose_stop is false')
        # 4. recorded before the stop
        if not re.search(r'let tracked = object == s\.tracked_object_id; fp_expose_check\(tracked\); '
                         r'm::watched_expose\(s, tag, tracked\)', c):
            errors.append('aliasing_watched.rs: the exposure is not recorded before the run may stop')
    stop = [b for f, b in fns.get('fp_expose_stop', [])]
    if len(stop) != 1 or 'WATCHED_FP.stubbed' not in code(stop[0]):
        errors.append('aliasing_footprint.rs: fp_expose_stop does not read the stub flag')
    setters = sorted({n for n in fns for f, b in fns[n] if re.search(r'\.stubbed = true', code(b))})
    if setters != ['watched_fp_stub_begin']:
        errors.append(f'the stub flag is set by {setters}, not by the stub\'s start alone')
    ca = code(open(os.path.join(root, 'kani-compiler', 'src', 'kani_middle', 'transform',
                                 'check_aliasing.rs')).read())
    start = re.search(r'Action::FpStubStart => \{(.*?)\} Action::FpMark \{ phase \} => \{', ca)
    if not start or not start.group(1).rstrip().endswith(
            'let model = self.model(KaniModel::WatchedFpStubBegin, vec![]); let ret = '
            'unit_place(body, span); body.insert_call(&model, source, position, vec![], ret);'):
        errors.append('check_aliasing.rs: the stub\'s start does not end with the model that sets '
                      'the stub flag')
    check = [b for f, b in fns.get('fp_expose_check', [])]
    if len(check) != 1 or not re.search(r'if !tracked \{ return; \} if !wfp!\(\)\.stubbed \{ '
                                        r'wfp!\(\)\.exposed_before_stub = true; \}', code(check[0])):
        errors.append('aliasing_footprint.rs: fp_expose_check does not record an exposure into the '
                      'tracked allocation before the first stub')
    gate = [b for f, b in fns.get('watched_fp_gate_ok', [])]
    if len(gate) != 1 or not re.search(r'let fragment = !f\.exposed_before_stub & ', code(gate[0])) \
            or 'ungated & f.covered & f.e_ok & fragment & outside_proof' not in code(gate[0]):
        errors.append('aliasing_footprint.rs: the gate does not require that no exposure into the '
                      'tracked allocation came before the first stub')
    writers = sorted({n for n in fns for f, b in fns[n] if 'exposed_before_stub = true' in code(b)})
    if writers != ['fp_expose_check']:
        errors.append(f'exposed_before_stub is set by {writers}')
    for e in errors:
        print(e)
    if not errors:
        print(f'{len(seen)} functions on a stub\'s path, none assumes')
    return 1 if errors else 0

if __name__ == '__main__':
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else '.'))
