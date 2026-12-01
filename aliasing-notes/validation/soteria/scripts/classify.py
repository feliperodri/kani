# Classify a soteria-rust exec log. Prints: verdict detail fuel_warning (space separated, no spaces inside).
import re, sys
log = open(sys.argv[1], errors="replace").read()
st = int(sys.argv[2])
fuel = "fuel" if "dropped because of fuel" in log else "-"
def out(v, d):
    d = re.sub(r"[^A-Za-z0-9|:.\-<>()/=]+", "_", d.strip())[:140] or "-"
    print(v, d, fuel); sys.exit(0)
if st == 124: out("TIMEOUT", "timeout")
if st in (137, 134) or "Out of memory" in log or "Stack overflow" in log:
    out("CRASH", "oom_or_signal_%d" % st)
if "error: Compilation error" in log or "Fatal (Frontend)" in log:
    m = re.search(r"error(\[E\d+\])?: (.+)", log.split("Compilation error",1)[-1]) if "Compilation error" in log else re.search(r"error(\[E\d+\])?: (.+)", log)
    out("COMPILE_ERROR", m.group(2) if m else "frontend")
if "No entry points found" in log: out("NO_ENTRY", "no_entry_points")
m = re.search(r"^warning: .*s\): (.*)", log, re.M)
if m:
    msg = m.group(1)
    if "unsupported feature" in msg:
        d = re.search(r"\n(.*(?:unsupported|Unsupported|not supported|opaque|Unhandled).*)", log.split(msg,1)[1])
        out("UNSUPPORTED", d.group(1) if d else msg)
    out("CRASH", msg + " " + (log.split(msg,1)[1].strip().splitlines() or [""])[0])
if re.search(r"^note: .*ran 0 branches", log, re.M): out("VANISHED", "all_paths_vanished")
if re.search(r"^error: .*: found issues in", log, re.M):
    kinds = re.findall(r"^(?:\S+:\d+:\d+: )?(bug|error|warning): (.+?) in [\w:<>{}#\- ]+$", log, re.M)
    msgs = [k[1] for k in kinds if not k[1].startswith(("Compil",))]
    alias = [x for x in msgs if x.startswith(("Aliasing error", "Tried freeing an allocation which was passed", "Protected ref invalidated"))]
    bugs = [k[1] for k in kinds if k[0] == "bug"]
    if alias: out("UB", "|".join(sorted(set(msgs))))
    if bugs: out("UB_OTHER", "|".join(sorted(set(msgs))))
    if msgs and all(x.startswith("Memory leak") for x in msgs): out("LEAK", "|".join(sorted(set(msgs))))
    out("PANIC", "|".join(sorted(set(msgs))) or "found_issues")
if re.search(r"^note: .*: done in .*ran \d+ branch", log, re.M) and st == 0: out("PASS", "ok")
out("ERROR", "exit_%d" % st)
