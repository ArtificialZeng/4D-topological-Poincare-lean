#!/usr/bin/env python3
"""Verify the accepted child complex and original stage and collar suppliers."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

scope = Path(__file__).resolve().parents[1]
worktree = scope.parents[2]
base = "79b5378677c4ca5476002e4cbe044b77f54233f5"
accepted = "d7611b58160073f36667da73d7fac7f34f8cd42a"
atlas = "8994923f7ed14150c083dddbd59630dd9ad6582e"
config_path = scope / "environment/environment.json"
config = json.loads(config_path.read_text())

def git_file(commit, relative):
    return subprocess.check_output(["git", "show", f"{commit}:{relative}"], cwd=worktree)

def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def committed(path, commit):
    assert path.read_bytes() == git_file(commit, path.relative_to(worktree)), path

roots = [Path(path) for path in config["LEAN_PATH"].split(":")]

def selected(name):
    relative = Path(name.replace(".", "/") + ".olean")
    return next(root / relative for root in roots if (root / relative).is_file())

def scope_dir(suffix):
    return scope.parent / ("lead_casson_actual_" + suffix)

prior = scope_dir("upper_branch_geometric_core")
prior_env = prior / "environment/environment.json"
committed(prior_env, accepted)
prior_config = json.loads(prior_env.read_text())
assert config["LEAN_PATH"] == str(scope / "objects") + ":" + prior_config["LEAN_PATH"]
assert all(config[key] == prior_config[key] for key in config if key != "LEAN_PATH")
head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=worktree, text=True).strip()
assert head == base

pins = {}

def bind(supplier, revision, name):
    source = supplier / f"source/{name}.lean"
    receipt = supplier / f"build/{name}-001.json"
    for path in (source, receipt, receipt.with_suffix(".source.lean.txt")):
        committed(path, revision)
    obj = selected(name)
    row = json.loads(receipt.read_text())
    assert row["exit_code"] == 0 and row["guard"] is None, name
    assert Path(row["command"][0]).resolve() == Path(config["lean"]).resolve(), name
    assert Path(row["command"][-1]).resolve() == obj.resolve(), name
    assert digest(source) == digest(receipt.with_suffix(".source.lean.txt")) == row["source_sha256"], name
    assert digest(obj) == row["olean_sha256"], name
    pins[name] = dict(source=str(source), source_sha256=digest(source),
                      receipt=str(receipt), receipt_sha256=digest(receipt),
                      object=str(obj), object_sha256=digest(obj), revision=revision)

for name in ("ActualUpperNativeGraph", "ActualUpperFirstMark", "ActualUpperFirstPhysical",
             "ActualUpperFirstChildComplex", "ActualUpperGraphAudit"):
    bind(prior, accepted, name)

bind(scope_dir("relative_upper_six_nullity"), base, "ActualUpperBranch")
bind(scope_dir("relative_upper_six_nullity"), base, "ActualUpperBranchAdjunction")
bind(scope_dir("corrected_frontier_nullity"), "eab94c7e7d", "ActualCorrectedStageAdjunction")
bind(scope_dir("explicit_seam_atlas"), atlas, "ActualExplicitSeamAtlas")

manifests = {}
for supplier, revision, groups in [
    (prior, accepted, ("direct", "stable435")),
    (scope_dir("relative_upper_six_nullity"), base, ("direct",)),
    (scope_dir("explicit_seam_atlas"), atlas, ("exact_suppliers",)),
]:
    manifest = supplier / "environment/dependencies.json"
    committed(manifest, revision)
    data = json.loads(manifest.read_text())
    for group in groups:
        for name, row in data[group].items():
            assert selected(name).resolve() == Path(row["object"]).resolve(), name
            for key in ("source", "receipt", "object", "trace"):
                if key in row:
                    assert digest(row[key]) == row[key + "_sha256"], (name, key)
    manifests[str(manifest)] = digest(manifest)

atlas_manifest = json.loads((scope_dir("explicit_seam_atlas") / "environment/dependencies.json").read_text())
earlier_manifest = Path(atlas_manifest["inherited_manifest"])
assert digest(earlier_manifest) == atlas_manifest["inherited_manifest_sha256"]
earlier = {row["module"]: row for row in json.loads(earlier_manifest.read_text())}
for name in ("SBA5BaseR2", "PCollStatementsR2"):
    row = earlier[name]
    assert selected(name).resolve() == Path(row["object"]).resolve()
    for key in ("source", "receipt", "object"):
        assert digest(row[key]) == row[key + "_sha256"], (name, key)
manifests[str(earlier_manifest)] = digest(earlier_manifest)

stable = {}
rows = []
for short in ("BoundaryPeriodicOutside", "FiniteNormalCharts", "FiniteGeneratorCorridor",
              "FiniteKinkAtlas", "FiniteOuterCoordinates"):
    name = "Poincare4D." + short
    obj = selected(name).resolve()
    trace = obj.with_suffix(".trace")
    data = json.loads(trace.read_text())
    log = data["log"][0]["message"]
    assert config["lean"] in log, name
    source = Path(re.search(r" (/\S*\.lean) -o ", log)[1])
    assert source.read_bytes() == git_file(base, "stable435/formal/" + name.replace(".", "/") + ".lean"), name
    source_hash = next(value for label, value in data["inputs"] if str(source) in label)
    object_hash = data["outputs"]["o"][0].split(".")[0]
    rows.append("(" + ", ".join(map(json.dumps, [str(source), source_hash, str(obj), object_hash, name])) + ")")
    stable[name] = dict(source=str(source), source_sha256=digest(source),
                        object=str(obj), object_sha256=digest(obj),
                        trace=str(trace), trace_sha256=digest(trace))

probe = scope / "dev/ActualUpperParentLakeHashes.lean"
probe.write_text("""import Lake.Build.Trace
#eval do
  for (src, wantSrc, obj, wantObj, name) in [
    """ + ",\n    ".join(rows) + """
  ] do
    let source ← Lake.computeTextFileHash src
    let object ← Lake.computeBinFileHash obj
    unless toString source == wantSrc && toString object == wantObj do
      throw (IO.userError s!"Canonical Lake hash mismatch for {name}")
    IO.println s!"STABLE_SOURCE_OBJECT_MATCH {name} {source} {object}"
""")
subprocess.run(["python3", str(scope / "environment/build.py"), "probe", probe.stem], check=True)
version = subprocess.check_output([config["lean"], "--version"], text=True).strip()
assert "version 4.35.0," in version
result = dict(base=base, accepted_child_complex=accepted, accepted_seam_atlas=atlas, toolchain=version,
              toolchain_sha256=digest(config["lean"]), environment_sha256=digest(config_path),
              direct=pins, inherited_manifests=manifests, stable435=stable,
              lake_hash_probe_sha256=digest(probe))
(scope / "environment/dependencies.json").write_text(json.dumps(result, indent=2) + "\n")
print(f"Verified {len(pins)} source/object receipts and {len(stable)} canonical stable435 trace bindings.")
