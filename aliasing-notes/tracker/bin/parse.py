#!/usr/bin/env python3
"""Turn runs/<label>/{kani.log,cbmc.tsv} (a -j 1 run) into CSV rows:
harness,status,detail,kani_secs,cbmc_secs,cbmc_peak_mb,cbmc_exit
status: verified | ub | inconclusive | other | timeout | oom | killed | compile_error | not_run"""
import csv, os, re, sys
out = sys.argv[1]
build = sys.argv[2] if len(sys.argv) > 2 else ""
label = os.path.basename(os.path.normpath(out))
log = open(os.path.join(out, "kani.log"), errors="replace").read().splitlines()
tsv = []
p = os.path.join(out, "cbmc.tsv")
if os.path.exists(p):
    for line in open(p):
        parts = line.rstrip("\n").split("\t")
        if len(parts) == 2:
            f = parts[0]; v = parts[1].split()
            tsv.append((f, v))
blocks = []  # (harness, lines)
cur = None
for line in log:
    l = re.sub(r"^Thread \d+: ", "", line)
    m = re.match(r"Checking harness (\S+)\.\.\.$", l)
    if m:
        cur = (m.group(1), []); blocks.append(cur); continue
    if cur is not None:
        cur[1].append(l)
def mangled_re(path):
    segs = path.split("::")
    return re.compile("".join(f"{len(s)}{re.escape(s)}.*" for s in segs[:-1]) + f"{len(segs[-1])}{re.escape(segs[-1])}\\.out$")
w = csv.writer(sys.stdout)
w.writerow(["run", "build", "harness", "status", "detail", "kani_secs", "cbmc_secs", "cbmc_peak_mb", "cbmc_exit"])
used = set()
for h, lines in blocks:
    text = "\n".join(lines)
    failed = []
    for i, l in enumerate(lines):
        if "Failed Checks:" in l:
            msg = l.split("Failed Checks:", 1)[1].strip()
            nxt = lines[i + 1] if i + 1 < len(lines) else ""
            m2 = re.search(r'line (\d+), in (\S+)', nxt)
            failed.append(msg + (f" @ {m2.group(2)}:{m2.group(1)}" if m2 else ""))
    t = re.search(r"Verification Time: ([\d.]+)s", text)
    kt = t.group(1) if t else ""
    if "VERIFICATION:- SUCCESSFUL" in text:
        st, d = "verified", ""
    elif "timed out" in text:
        st, d = "timeout", ""
    elif "run out of memory" in text:
        st, d = "oom", ""
    elif "failed with status 9" in text or "status 137" in text:
        st, d = "killed", "CBMC killed (signal 9)"
    elif failed:
        inc = [f for f in failed if "Kani's aliasing checks" in f or "track at most" in f]
        ub = [f for f in failed if "(aliasing checks)" in f and f not in inc]
        if inc and not ub:
            st = "inconclusive"
        elif ub:
            st = "ub"
        else:
            st = "other"
        d = " | ".join(sorted(set(failed)))
    elif "VERIFICATION:- FAILED" in text:
        m0 = re.search(r"\*\* 0 of (\d+) failed", text)
        st, d = "other", (f"CBMC exited with status 6 after reporting 0 of {m0.group(1)} checks failed" if m0 else " ".join(l for l in lines if l.strip())[:300])
    else:
        st, d = "not_run", ""
    cs = cm = ce = ""
    r = mangled_re(h)
    for i, (f, v) in enumerate(tsv):
        if i not in used and r.search(f):
            used.add(i); cs, cm, ce = v[0], str(int(v[1]) // 1024), (v[2] if len(v) > 2 else ""); break
    w.writerow([label, build, h, st, d, kt, cs, cm, ce])
if not any(st for st in []):
    pass
whole = "\n".join(log)
fail = None
if "memory allocation of" in whole and "could not compile" in whole:
    fail = ("oom", "kani-compiler out of memory (compile aborted)")
elif "goto-instrument exited" in whole and "Out of memory" in whole:
    fail = ("oom", "goto-instrument out of memory (job aborted)")
elif "goto-instrument exited" in whole:
    fail = ("other", "goto-instrument failed: " + next((l for l in log if "goto-instrument exited" in l), ""))
elif "could not compile" in whole or "Failed to execute cargo" in whole:
    fail = ("compile_error", next((l for l in log if l.startswith("error")), ""))
if fail and (not blocks or blocks[-1][1] == [] or not any("VERIFICATION" in l for l in blocks[-1][1])):
    w.writerow([label, build, (os.environ.get("HARNESS") or "<job>"), fail[0], fail[1], "", "", "", ""])
