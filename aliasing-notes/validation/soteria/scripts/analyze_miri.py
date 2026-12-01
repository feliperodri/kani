# Join Soteria's Miri-corpus results with Miri's and Kani's verdicts (latest Kani CSV).
import csv, collections, sys
K = {r["file"]: r for r in csv.DictReader(open("/local/home/felisous/exp/alias/miri-corpus/results-0e902a603-patched.csv"))}
M = {r["file"]: r for r in csv.DictReader(open("/local/home/felisous/exp/alias/miri-corpus/ported/manifest.csv"))}
S = {r["id"]: r for r in csv.DictReader(open("results/miri.csv"))}
def scls(v):
    return {"UB": "UB", "UB_OTHER": "UB", "PASS": "pass"}.get(v, "inconclusive")
def kcls(v):
    return {"UB": "UB", "pass": "pass"}.get(v, "inconclusive")
def conf(tool, miri):
    if tool == "inconclusive" or miri not in ("UB", "pass"): return "inconclusive/other"
    if tool == miri: return "both " + tool
    return "missed UB" if miri == "UB" else "false alarm"
rows = []
for f in sorted(S):
    s, k = S[f], K[f]
    mi = k["miri_tb"]
    rows.append(dict(file=f, threads=M[f]["threads"], miri_tb=mi, kani=k["kani"], kani_secs=k["kani_secs"],
                     soteria=s["verdict"], soteria_detail=s["detail"], soteria_secs=s["secs"],
                     soteria_rss_kb=s["maxrss_kb"], s_class=conf(scls(s["verdict"]), mi),
                     k_class=conf(kcls(k["kani"]), mi)))
with open("results/miri_joined.csv", "w", newline="") as fh:
    w = csv.DictWriter(fh, fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)
cs = collections.Counter(r["s_class"] for r in rows); ck = collections.Counter(r["k_class"] for r in rows)
for c in ["both UB", "both pass", "missed UB", "false alarm", "inconclusive/other"]:
    print(f"{c:20s} soteria={cs[c]:4d} kani={ck[c]:4d}")
print("cross", collections.Counter((r["s_class"], r["k_class"]) for r in rows).most_common())
