# Markdown tables for the verify-rust-std comparison (run after analyze_vstd.py).
import csv, statistics as st
rows = list(csv.DictReader(open("results/vstd_joined.csv")))
KANI_TIMEOUT = {("ch6", "non_null_check_add"), ("ch6", "non_null_check_read_unaligned")}  # STATUS.md: 900 s
def kv(r):
    if (r["challenge"], r["harness"]) in KANI_TIMEOUT: return "timeout (900 s)"
    if r["challenge"] == "ch13" and r["kani"] == "FAIL": return "out of memory (12 GB)"
    if r["challenge"] == "ch13": return "fail (no CBMC record)"
    return {"pass": "pass", "FAIL": "fail"}.get(r["kani"], r["kani"])
def sv(r):
    return {"PASS": "pass", "TIMEOUT": "timeout (1800 s)", "UB_OTHER": "UB reported", "UB": "aliasing UB"}.get(r["soteria"], r["soteria"])
print("| Challenge | Harnesses run | Soteria pass / other | Kani pass / other | Soteria median / max time | Soteria median / max RSS | Kani CBMC median / max time | Kani CBMC median / max RSS |")
print("|---|---|---|---|---|---|---|---|")
for ch, name in [("ch9", "Ch9 `Duration`"), ("ch14", "Ch14 `convert::num`"), ("ch6", "Ch6 `NonNull` (sample)"), ("ch13", "Ch13 `CStr`")]:
    rs = [r for r in rows if r["challenge"] == ch]
    s = sorted(float(r["secs"]) for r in rs); m = sorted(int(r["rss_kb"]) for r in rs)
    ks = sorted(float(r["kani_secs"]) for r in rs if r["kani_secs"]); km = sorted(int(r["kani_rss_kb"]) for r in rs if r["kani_rss_kb"])
    sp = sum(r["soteria"] == "PASS" for r in rs); kp = sum(kv(r) == "pass" for r in rs)
    f = lambda x: f"{x:.1f} s" if x < 100 else f"{x:.0f} s"
    g = lambda x: f"{x/1024:.0f} MB" if x < 1024**2 else f"{x/1024**2:.1f} GB"
    print(f"| {name} | {len(rs)} | {sp} / {len(rs)-sp} | {kp} / {len(rs)-kp} | {f(st.median(s))} / {f(s[-1])} | {g(st.median(m))} / {g(m[-1])} | "
          + (f"{f(st.median(ks))} / {f(ks[-1])} | {g(st.median(km))} / {g(km[-1])} |" if ks else "| |"))
print()
print("| Challenge | Harness | Kani | Kani CBMC time / RSS | Soteria | Soteria time / RSS |")
print("|---|---|---|---|---|---|")
for r in rows:
    if r["challenge"] == "ch14": continue
    kt = f"{float(r['kani_secs']):.0f} s / {int(r['kani_rss_kb'])/1024**2:.1f} GB" if r["kani_secs"] else "n/a"
    print(f"| {r['challenge']} | `{r['harness']}` | {kv(r)} | {kt} | {sv(r)} | {float(r['secs']):.1f} s / {int(r['rss_kb'])/1024:.0f} MB |")
