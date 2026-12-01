# Kani verdict x Miri Tree Borrows verdict matrix of a corpus CSV.
import csv, sys
from collections import Counter
rows = list(csv.DictReader(open(sys.argv[1])))
def k(r):
    v = r['kani']
    return {'UB': 'UB', 'pass': 'pass', 'UNKNOWN': 'inconclusive', 'TIMEOUT': 'timeout',
            'COMPILE_ERROR': 'compile error'}.get(v, 'other failure')
def m(r): return {'UB': 'UB', 'pass': 'pass'}.get(r['miri_tb'], 'error')
c = Counter((k(r), m(r)) for r in rows)
for kv in ['UB', 'pass', 'inconclusive', 'timeout', 'other failure', 'compile error']:
    print(f"{kv:14}", *(f"{c[(kv, mv)]:4}" for mv in ['UB', 'pass', 'error']))
