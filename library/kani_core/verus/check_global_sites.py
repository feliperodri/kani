#!/usr/bin/env python3
"""Check, on the source, the sites of the ungated gate's check of globals (the script-based test
`aliasing_global_sites` runs this).

usage: check_global_sites.py <kani repository root>

The stub theorem's covered placement needs: if the tracked object is a global of the program (an
object that exists from its start), no pointer of a stub's call points into it. The gate fails
closed otherwise. What a proof cannot see is that the code computes and checks that; this
script checks it on the source:
  1. Kani's library declares the hook `is_global_object` (marker `GlobalObjectHook`), and the
     compiler registers its codegen (`KaniHook::GlobalObject`), which only calls the goto
     function `GLOBAL_OBJECT_FN` after declaring it (`declare_global_object_fn`).
  2. The body of `GLOBAL_OBJECT_FN` (`codegen_global_object_fn`) tests every symbol of the symbol
     table that is of static lifetime or a function with a body (a foreign function without one
     is no object a place accesses), other than types, macros and parameters,
     and returns false only after all of them; the compiler generates it after the codegen of
     every item of the harness (the loop of `codegen_function`), so every global has its symbol.
  3. The placement check's end (`watched_fp_args_end`) sets `global_hit` from `is_global_object`
     of the tracked object where a pointer of the call counts; only its start
     (`watched_fp_args_begin`) and the state's initial value set it otherwise.
  4. `watched_fp_gate_global_ok` passes only outside specification mode with `global_hit` false
     (or in specification mode, where the gate's own check fails).
  5. The compiler emits that check, as a footprint gate check with its own message, wherever the
     gate may pass (`if ungated`), right after the gate's check.
Exit status 0 when every check holds."""
import os, re, sys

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
        out.append((m.group(1), text[i:j + 1]))
    return out

def code(body):
    """The body without comments, with whitespace collapsed."""
    return re.sub(r'\s+', ' ', re.sub(r'//[^\n]*', '', body))

def main(root):
    errors = []
    read = lambda p: open(os.path.join(root, p)).read()
    mem = read('library/kani_core/src/mem.rs')
    fp = read('library/kani_core/src/aliasing_footprint.rs')
    hooks = read('kani-compiler/src/codegen_cprover_gotoc/overrides/hooks.rs')
    iface = read('kani-compiler/src/codegen_cprover_gotoc/compiler_interface.rs')
    funcs = read('kani-compiler/src/kani_middle/kani_functions.rs')
    ca = read('kani-compiler/src/kani_middle/transform/check_aliasing.rs')

    def body_of(text, name, where):
        for n, b in functions(text):
            if n == name:
                return code(b)
        errors.append(f'{where}: no function {name}')
        return ''

    # 1. the hook
    if not re.search(r'#\[kanitool::fn_marker = "GlobalObjectHook"\]\s*#\[inline\(never\)\]\s*'
                     r'pub\(crate\) fn is_global_object\(_obj: usize\) -> bool \{\s*kani_intrinsic\(\)',
                     mem):
        errors.append('mem.rs: no hook is_global_object with the marker GlobalObjectHook')
    if not re.search(r'#\[strum\(serialize = "GlobalObjectHook"\)\]\s*GlobalObject,', funcs):
        errors.append('kani_functions.rs: KaniHook::GlobalObject does not have its marker')
    if '(KaniHook::GlobalObject, Rc::new(GlobalObject))' not in hooks:
        errors.append('hooks.rs: the GlobalObject hook is not registered')
    handles = [code(b) for n, b in functions(hooks) if n == 'handle']
    glob = [b for b in handles if 'declare_global_object_fn' in b]
    if len(glob) != 1 or 'function.call(vec![obj])' not in glob[0]:
        errors.append('hooks.rs: the GlobalObject hook does not call the declared goto function')
    decl = body_of(hooks, 'declare_global_object_fn', 'hooks.rs')
    if 'self.uses_global_object = true;' not in decl or 'GLOBAL_OBJECT_FN' not in decl:
        errors.append('hooks.rs: declare_global_object_fn does not mark the function as used')
    # 2. the generated body
    gen = body_of(hooks, 'codegen_global_object_fn', 'hooks.rs')
    need = [
        r'if !self\.uses_global_object \{ return; \}',
        r'self \.symbol_table \.iter\(\) \.filter\(\|\(_, sym\)\| \{ !sym\.is_type && !sym\.is_macro '
        r'&& !sym\.is_parameter && \(sym\.is_static_lifetime \|\| \(sym\.typ\.is_code\(\) && !matches!\(sym\.value, SymbolValues::None\)\)\) '
        r'&& sym\.name != symbol\.name \}\)',
        r'Stmt::if_then_else\( obj\.clone\(\)\.eq\(object\), Stmt::ret\(Some\(Expr::c_true\(\)\), loc\), None, loc, \)',
        r'stmts\.push\(Stmt::ret\(Some\(Expr::c_false\(\)\), loc\)\);',
        r'update_fn_declaration_with_definition\(GLOBAL_OBJECT_FN, Stmt::block\(stmts, loc\)\)',
    ]
    pos = 0
    for e in need:
        m = re.search(e, gen[pos:])
        if not m:
            errors.append(f'hooks.rs: codegen_global_object_fn does not have, in order: {e}')
            break
        pos += m.end()
    loop = iface.find('|ctx| ctx.codegen_function(instance)')
    call = iface.find('gcx.codegen_global_object_fn();')
    if loop < 0 or call < 0 or call < loop or iface.count('gcx.codegen_global_object_fn();') != 1:
        errors.append('compiler_interface.rs: codegen_global_object_fn is not called once, after '
                      'the codegen of every item')
    # 3. global_hit
    b = body_of(fp, 'watched_fp_args_end', 'aliasing_footprint.rs')
    if not re.search(r'f\.global_hit = \(f\.a_count > 0\) && '
                     r'super::mem::is_global_object\(wfp_m!\(\)\.tracked_object_id\);', b):
        errors.append('aliasing_footprint.rs: watched_fp_args_end does not set global_hit from '
                      'is_global_object of the tracked object')
    writers = [n for n, bd in functions(fp) if re.search(r'\.global_hit =', code(bd))]
    if sorted(writers) != ['watched_fp_args_begin', 'watched_fp_args_end']:
        errors.append(f'aliasing_footprint.rs: global_hit is written by {writers}')
    if 'f.global_hit = false;' not in body_of(fp, 'watched_fp_args_begin', 'aliasing_footprint.rs'):
        errors.append('aliasing_footprint.rs: watched_fp_args_begin does not reset global_hit')
    # 4. the check's model
    b = body_of(fp, 'watched_fp_gate_global_ok', 'aliasing_footprint.rs')
    if b.strip() != '{ (wfp_calls!(spec) != 0) || !wfp!().global_hit }':
        errors.append(f'aliasing_footprint.rs: watched_fp_gate_global_ok is {b!r}')
    if not re.search(r'#\[kanitool::fn_marker = "WatchedFpGateGlobalOkModel"\]', fp):
        errors.append('aliasing_footprint.rs: watched_fp_gate_global_ok has no marker')
    # 5. the compiler's check
    c = code(ca)
    m = re.search(r'body\.insert_check\( &self\.pass\.footprint_gate, source, position, '
                  r'Some\(gate_ok\), &msg, \); (.{0,900})', c)
    if not m:
        errors.append('check_aliasing.rs: no gate check')
    else:
        after = m.group(1)
        if not re.match(r'if ungated \{ let global_ok = body\.new_local\(Ty::bool_ty\(\), span, '
                        r'Mutability::Not\); let model = self\.model\(KaniModel::WatchedFpGateGlobalOk, '
                        r'vec!\[\]\); body\.insert_call\( &model, source, position, vec!\[\], '
                        r'Place::from\(global_ok\), \); body\.insert_check\( &self\.pass\.footprint_gate, '
                        r'source, position, Some\(global_ok\), MSG_FP_GATE_GLOBAL, \);', after):
            errors.append('check_aliasing.rs: the gate check of globals does not follow the '
                          'gate check where the gate may pass')
    if c.count('KaniModel::WatchedFpGateGlobalOk') != 1:
        errors.append('check_aliasing.rs: the check of globals is emitted more than once')
    for e in errors:
        print(e)
    return 1 if errors else 0

if __name__ == '__main__':
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else '.'))
