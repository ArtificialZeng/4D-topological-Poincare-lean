#!/usr/bin/env python3
import datetime, hashlib, json, pathlib, subprocess, sys, time

root = pathlib.Path(__file__).resolve().parent.parent.parent
prog = root / "PROGRESS.md"

def log_prog(msg: str) -> None:
    ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    line = f"[{ts}] {msg}\n"
    with prog.open("a") as f:
        f.write(line)
    print(line, end="", flush=True)

log_prog("PROBE_FAIL 011-ProbeTail5 rc=1 (fixed subtype_mk placeholder in MiddleR5F & redundant norm_num in PackageR5F)")

# 1. Check line counts & receipts of 7 built modules
for sp in sorted((root / "source").glob("*.lean")):
    nlines = len(sp.read_text().splitlines())
    assert nlines <= 300, f"{sp.name} has {nlines} > 300 lines!"
for p in sorted((root / "build").glob("*.json")):
    d = json.loads(p.read_text())
    mod_name = d["module"]
    if d["exit_code"] == 0:
        s = hashlib.sha256((root / "source" / (mod_name + ".lean")).read_bytes()).hexdigest()
        assert s == d["source_sha256"], f"Hash mismatch on {mod_name}"

# 2. Regenerate ProbeTail5.lean
mods = ["H3YModelBMono", "H3YModelBStage", "H3YModelBCompl", "H3YModelMiddleR5F", "H3YModelPackageR5F"]
out = ["import H3YModelNegHelper\nimport H3YModelLift\nimport H3YChecksR5F\nimport Lean\n"]
for m in mods:
    lines = [l for l in (root / "source" / (m + ".lean")).read_text().splitlines(True) if not l.startswith("import ")]
    out.append(f"-- === BEGIN {m} ===\n" + "".join(lines))
audit_lines = [l for l in (root / "dev/probe/AuditModelR18.lean").read_text().splitlines(True) if not l.startswith("import ")]
gate_part = []
for l in audit_lines:
    gate_part.append(l)
    if l.strip() == "end GateRootChecks":
        break
out.append("".join(gate_part) + """
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let localList := env.constants.map₂.toList
  for (n, ci) in localList do
    if ci.isAxiom || ci.isUnsafe || ci.isPartial then
      throwError "Prohibited local decl flag on {n}"
    if (n.toString.splitOn "_unsafe_rec").length > 1 then
      throwError "Generated recursion companion {n}"
  logInfo m!"ProbeTail5 local constant check passed: local_consts={localList.length}"

#print axioms Poincare4D.H3Y.activePackageR5F_inhabited
#print axioms Poincare4D.H3Y.bActiveModel_is_active
#print axioms Poincare4D.H3Y.bActiveModel_obstruction_free
""")
(root / "dev/probe/ProbeTail5.lean").write_text("".join(out))

# 3. Run ProbeTail5
log_prog("probing ProbeTail5 (attempt 2)")
r = subprocess.run(["python3", "dev/probe/run.py", "dev/probe/ProbeTail5.lean"], cwd=root, capture_output=True, text=True)
print("\n".join(r.stdout.splitlines()[-25:]), flush=True)
if r.returncode != 0:
    log_prog(f"PROBE_FAIL ProbeTail5 rc={r.returncode}")
    sys.exit(r.returncode)
log_prog("PROBE_OK ProbeTail5 exit=0")

# 4. Official builds in dependency order (strictly one Lean process at a time)
for m in mods:
    log_prog(f"building {m}")
    rb = subprocess.run(["python3", "environment/build.py", m], cwd=root, capture_output=True, text=True)
    if rb.returncode == 124 and "WATCHDOG_KILL_TIME" in rb.stdout:
        log_prog(f"BUILD_TIMEOUT {m} rc=124 under load; waiting 15s and retrying once unchanged")
        time.sleep(15)
        rb = subprocess.run(["python3", "environment/build.py", m], cwd=root, capture_output=True, text=True)
    print("\n".join(rb.stdout.splitlines()[-15:]), flush=True)
    if rb.returncode != 0:
        log_prog(f"BUILD_FAIL {m} rc={rb.returncode}")
        sys.exit(rb.returncode)
    log_prog(f"BUILD_OK {m} exit=0")

# 5. Verify all 12 source modules have matching exit=0 latest receipts
for sp in sorted((root / "source").glob("*.lean")):
    mod = sp.stem
    recs = sorted((root / "build").glob(mod + "-*.json"))
    assert recs, f"Missing receipt for {mod}"
    latest = json.loads(recs[-1].read_text())
    sh = hashlib.sha256(sp.read_bytes()).hexdigest()
    assert latest["exit_code"] == 0 and latest["source_sha256"] == sh, f"Receipt mismatch on {mod}: {recs[-1].name}"
    print(f"VERIFIED {mod}: {recs[-1].name} exit=0 sha256={sh[:12]}...", flush=True)

# 6. Run full AuditModelR18 probe
log_prog("probing AuditModelR18")
ra = subprocess.run(["python3", "dev/probe/run.py", "dev/probe/AuditModelR18.lean"], cwd=root, capture_output=True, text=True)
print("\n".join(ra.stdout.splitlines()[-25:]), flush=True)
if ra.returncode != 0:
    log_prog(f"AUDIT_FAIL AuditModelR18 rc={ra.returncode}")
    sys.exit(ra.returncode)
log_prog("AUDIT_OK AuditModelR18 exit=0")
