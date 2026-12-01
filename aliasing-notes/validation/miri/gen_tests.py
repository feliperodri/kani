import re, subprocess, sys, os, tempfile
src, dst, kani = sys.argv[1], sys.argv[2], sys.argv[3]
misses = set()
work = tempfile.mkdtemp(prefix='claude-gen.')
for f in sorted(x for x in os.listdir(src) if x.endswith('.rs')):
    name = f[:-3]
    text = open(os.path.join(src, f)).read()
    harness = name
    text = text.replace('#[cfg_attr(kani, kani::proof)]', '#[kani::proof]')
    text = re.sub(r'#\[cfg_attr\(kani, (kani::unwind\(\d+\))\)\]', r'#[\1]', text)
    text = text.replace('fn main()', f'fn {harness}()')
    inner_attrs = ''.join(l + '\n' for l in text.splitlines() if l.startswith('#!['))
    body = '\n'.join(l for l in text.splitlines() if not l.startswith('#!['))
    header = '// Copyright Kani Contributors\n// SPDX-License-Identifier: Apache-2.0 OR MIT\n// kani-flags: -Z aliasing-checks\n\n'
    out_name = ('fixme_' + name) if name in misses else name
    path = os.path.join(dst, out_name + '.rs')
    open(path, 'w').write(header + inner_attrs + ('\n' if inner_attrs else '') + body.strip('\n') + '\n')
    if name in misses:
        exp = 'Failed Checks: Undefined Behavior: memory accessed through a reference or pointer whose borrow was invalidated by a conflicting access (aliasing checks)\nVERIFICATION:- FAILED\n'
    else:
        r = subprocess.run([kani, path, '-Z', 'aliasing-checks'], cwd=work, capture_output=True, text=True, timeout=900)
        fails = sorted(set(l for l in r.stdout.splitlines() if l.startswith('Failed Checks:')))
        verdict = [l for l in r.stdout.splitlines() if l.startswith('VERIFICATION:-')]
        exp = ''.join(l + '\n' for l in fails) + (verdict[-1] + '\n' if verdict else 'NO VERDICT\n')
    open(os.path.join(dst, out_name + '.expected'), 'w').write(exp)
    print(out_name, '|', exp.strip().replace('\n', ' / '))
