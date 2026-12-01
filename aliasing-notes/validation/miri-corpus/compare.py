# Compare two corpus result CSVs: agreement classes and per-test changes.
# Usage: compare.py old.csv new.csv
import csv, sys
def load(f): return {r['file']: r for r in csv.DictReader(open(f))}
def cls(r):
    k, tb = r['kani'], r['miri_tb']
    miri_ub = tb == 'UB'
    if k == 'UB': return 'agree-UB' if miri_ub else 'FALSE-POSITIVE'
    if k == 'pass': return 'MISSED-UB' if miri_ub else 'agree-pass'
    if k == 'TIMEOUT': return 'timeout'
    return 'inconclusive'
old, new = load(sys.argv[1]), load(sys.argv[2])
from collections import Counter
for name, d in (('old', old), ('new', new)):
    c = Counter(cls(r) for f, r in d.items() if f in new)
    print(name, dict(sorted(c.items())))
for f in sorted(new):
    if f in old and cls(old[f]) != cls(new[f]):
        print(f'{f}: {cls(old[f])} -> {cls(new[f])} ({old[f]["kani"]} -> {new[f]["kani"]}, {float(old[f]["kani_secs"]):.0f}s -> {float(new[f]["kani_secs"]):.0f}s)')
