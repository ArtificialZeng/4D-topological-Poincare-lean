#!/usr/bin/env python3
"""Verify integrated inputs, local receipts and Lean's actual module paths."""

import hashlib
import json
import subprocess
import sys
from datetime import datetime
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TREE = ROOT.parents[2]
TREES = TREE.parent
BASE = "d13fbfca8356eb81f4a8ae184aed2ac65568fcd3"
MIXED = "2771a773c54d3dc8c4b110a013dfc6fbb6b57f0e"
CONFIG = ROOT / "environment/environment.json"
CONFIG_DATA = json.loads(CONFIG.read_bytes())
LEAN = Path(CONFIG_DATA["lean"])
SEARCH = [Path(p) for p in CONFIG_DATA["LEAN_PATH"].split(":")] + [LEAN.parents[1] / "lib/lean"]


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def git(tree, *args):
    return subprocess.check_output(["git", "-C", str(tree), *args])


def pin(tree, commit, p):
    require(git(tree, "show", f"{commit}:{p.relative_to(tree)}") == p.read_bytes(),
            f"Different Git bytes: {commit}:{p}")


def resolve(module):
    parts = module.split(".")
    rel = Path(*parts).with_suffix(".olean")
    first = next((p for p in SEARCH if (p / parts[0]).is_dir() or
                  (p / parts[0]).with_suffix(".olean").is_file()), None)
    require(first is not None and (first / rel).is_file(), f"Unresolved {module}")
    options = {(p / rel).resolve() for p in SEARCH if (p / rel).is_file()}
    require(len(options) < 2 or len({digest(p) for p in options}) == 1,
            f"Conflicting objects for {module}")
    return first / rel


def verify(module, receipt, commit=None, prior=None):
    r = json.loads(receipt.read_bytes())
    obj = resolve(module)
    src = receipt.parents[1] / "source" / f"{module}.lean"
    if commit:
        worktree = next(p for p in src.parents if p.parent == TREES)
        for p in (src, receipt):
            pin(worktree, commit, p)
    require(r["exit_code"] == 0 and not (r.get("watchdog_reason") or r.get("watchdog_kill")),
            f"Failed receipt {receipt}")
    require(Path(r["command"][0]) == LEAN and str(src) in r["command"] and
            Path(r["command"][-1]).resolve() == obj.resolve() and "-DmaxHeartbeats=8000000" in r["command"],
            f"Different compiler/source/object {receipt}")
    elapsed = (datetime.fromisoformat(r["finished_at"]) - datetime.fromisoformat(r["started_at"])).total_seconds()
    peak = r.get("peak_rss_bytes", r.get("peak_rss_kb", 0) * 1024)
    require(0 < elapsed <= 240 and 0 < peak <= 8 * 1024**3, f"Guard failure {receipt}")
    env = Path(r.get("environment_snapshot", r["environment"]))
    require(digest(env) == r["environment_sha256"], f"Environment drift {receipt}")
    if not commit:
        require(digest(CONFIG) == r["environment_sha256"] and
                CONFIG_DATA["watchdog"]["timeout_seconds"] == 240 and
                CONFIG_DATA["watchdog"]["rss_limit_bytes"] == 8 * 1024**3 and
                digest(ROOT / "environment/build.py") == r["wrapper_sha256"],
                f"Different local guard {receipt}")
    sh, oh = digest(src), digest(obj)
    require(sh == r["source_sha256"] == r["source_sha256_after"] ==
            digest(Path(r["source_snapshot"])) == r["source_snapshot_sha256"] and
            oh == r["olean_sha256"] and digest(Path(r["log_path"])) == r["log_sha256"],
            f"Source, object, or log drift {receipt}")
    result = {"receipt": str(receipt), "receipt_sha256": digest(receipt),
              "source": str(src), "source_sha256": sh, "object_sha256": oh,
              "resolved_olean": str(obj), "seconds": elapsed, "peak_rss_bytes": peak}
    if commit:
        result["commit"] = commit
    if prior:
        require(all(result[key] == prior[key] for key in
                    ("receipt_sha256", "source_sha256", "object_sha256")),
                f"Different inherited binding {module}")
    return result


require(git(TREE, "rev-parse", "HEAD").decode().strip() == BASE, "Wrong author base")
old = ROOT.parent / "lead_whitney_h3_original_protected_mixed_transversality"
manifest = old / "VERIFICATION.json"
pin(TREE, MIXED, manifest)
prior = json.loads(manifest.read_bytes())
require(prior["status"] == "PASS" and prior["base"] == BASE, "Wrong inherited verification")
inputs = {m: verify(m, Path(b["receipt"]), MIXED, b) for m,b in prior["local_builds"].items()}
for m in ("H3Target", "H3OriginalNoTriplesRaw", "H3MiddleDiskAdmission", "H3OriginalSheetPairRaw"):
    b = prior["input_bindings"][m]
    inputs[m] = verify(m, Path(b["receipt"]), b["commits"][0], b)

for m, suffix, commit in (
    ("Section10Geometry", "003", "a43a6b24f5b94ffedd5e4c4f634a44ff8ab3c2bf"),
    ("Section10GeometryR2", "002", "b680846f9c6128652646469d8ecd906bde1b5104"),
):
    inputs[m] = verify(m, TREES / "codex-4/research/git_codex/lead_section10_skeleton/build"
                       / f"{m}-{suffix}.json", commit)
m = "H2R5PortPostPassRaw"
inputs[m] = verify(m, TREES / f"claude-q/research/git_claude/lead_h2_export_r5/build/{m}-001.json",
                   "da455c941e123406465ceb53aec2b7a0437529b5")

m = "DifferentialGeometry.Topology.InvarianceOfDomainManifold"
obj = resolve(m)
dg = LEAN.parents[3] / "stable435/differential-geometry"
commit = "fd2f07fba4c6c102ba626c59153ad98da8f0d442"
src = (dg / Path(*m.split("."))).with_suffix(".lean")
pin(dg, commit, src)
trace = obj.resolve().with_suffix(".trace")
tj = json.loads(trace.read_bytes())
cmd = tj["log"][0]["message"]
require(digest(obj) == "06a3f81e88e77dd9aff06461d94b9dfbedc6075cf9574e4f448389549d52abc4" and
        digest(trace) == "af9c3b9fae1125a2a76a610d2005b3054f675a149fa4d235aafedcf47eebf638" and
        not tj["synthetic"] and f"{LEAN} {src} -o {obj.resolve()}" in cmd and
        tj["outputs"]["o"] == [obj.resolve().with_suffix(".olean.hash").read_text() + ".olean"],
        "Different stable library invariance-of-domain build")
inputs[m] = {"commit": commit, "source": str(src), "source_sha256": digest(src),
             "resolved_olean": str(obj), "object_sha256": digest(obj),
             "lake_trace": str(trace), "trace_sha256": digest(trace)}
print(f"INPUT BINDINGS PASS {len(inputs)}", flush=True)
if "--inputs-only" in sys.argv:
    raise SystemExit(0)

scope = ("H3SelectedSphereTopology", "H3SelectedSphereNative", "H3SelectedSphereSmooth",
         "H3SelectedSphereConsumer", "H3SelectedSphereAudit")
local = {m: verify(m, sorted((ROOT / "build").glob(f"{m}-*.json"))[-1]) for m in scope}
audit = Path(local[scope[-1]]["receipt"]).with_suffix(".log")
lines = audit.read_text().splitlines()
marks = [l.split("AUDIT PASS", 1)[1] for l in lines if "AUDIT PASS owned=" in l]
require(len(marks) == 1, "Absent or ambiguous audit")
providers = {}
imports = {}
for line in lines:
    if line.startswith("PROVIDER "):
        _, m, p = line.split(maxsplit=2)
        require(Path(p).resolve() == Path(inputs[m]["resolved_olean"]).resolve(),
                f"Different compiler provider {m}")
        providers[m] = p
    if line.startswith("IMPORT_MODULE "):
        m = line.split()[1]
        imports[m] = str(resolve(m))
require(len(providers) == 9 and len(imports) > 100, "Incomplete Lean inventory")
v = {"status": "PASS", "base": BASE, "mixed_integration": MIXED,
     "inherited_manifest_sha256": digest(manifest),
     "official_lean": subprocess.check_output([str(LEAN), "--version"], text=True).strip(),
     "environment_sha256": digest(CONFIG), "audit": "AUDIT PASS" + marks[0],
     "providers": providers, "inputs": inputs, "local_builds": local, "checked_imports": len(imports),
     "import_resolution_sha256": hashlib.sha256(json.dumps(imports, sort_keys=True).encode()).hexdigest()}
(ROOT / "VERIFICATION.json").write_text(json.dumps(v, indent=2) + "\n")
print(f"BINDING PASS {len(local)} local modules and {len(imports)} import resolutions")
