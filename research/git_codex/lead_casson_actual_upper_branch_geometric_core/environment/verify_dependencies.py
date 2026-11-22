#!/usr/bin/env python3
"""Verify the original branch and the native stable435 graph and collar suppliers."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

scope = Path(__file__).resolve().parents[1]
worktree = scope.parents[2]
base = "79b5378677c4ca5476002e4cbe044b77f54233f5"
previous = scope.parent / "lead_casson_actual_relative_upper_six_nullity"
environment = scope / "environment/environment.json"
config = json.loads(environment.read_text())
prior_env = previous / "environment/environment.json"
old = json.loads(prior_env.read_text())
roots = [Path(path) for path in config["LEAN_PATH"].split(":")]
assert roots == [scope / "objects", previous / "objects", *map(Path, old["LEAN_PATH"].split(":"))]
assert all(config[key] == old[key] for key in config if key != "LEAN_PATH")

def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def read_git(path, commit=base):
    return subprocess.check_output(["git", "show", f"{commit}:{path}"], cwd=worktree)

def selected(module):
    relative = Path(module.replace(".", "/") + ".olean")
    return next(root / relative for root in roots if (root / relative).is_file())

dep = previous / "environment/dependencies.json"
for path in (dep, prior_env):
    assert path.read_bytes() == read_git(path.relative_to(worktree))
record = json.loads(dep.read_text())
assert record["environment_sha256"] == sha(prior_env)
for name, item in record["direct"].items():
    assert selected(name).resolve() == Path(item["object"]).resolve()
    for key in ("source", "object", "receipt"):
        assert sha(item[key]) == item[key + "_sha256"]

direct = {}
for name in ("ActualUpperBranch", "ActualUpperBranchAdjunction", "ActualUpperBranchKill",
             "ActualRelativeUpperSixNullity"):
    source = previous / f"source/{name}.lean"
    receipt = previous / f"build/{name}-001.json"
    obj = selected(name)
    data = json.loads(receipt.read_text())
    assert source.read_bytes() == read_git(source.relative_to(worktree))
    assert receipt.read_bytes() == read_git(receipt.relative_to(worktree))
    assert data["command"][0] == config["lean"] and data["exit_code"] == 0
    assert Path(data["command"][-1]).resolve() == obj.resolve()
    assert data["source_sha256"] == sha(source) == sha(receipt.with_suffix(".source.lean.txt"))
    assert data["olean_sha256"] == sha(obj)
    direct[name] = dict(source=str(source), source_sha256=sha(source),
                        object=str(obj), object_sha256=sha(obj), receipt=str(receipt),
                        receipt_sha256=sha(receipt))

modules = [
    "FiniteKinkCoreGraph", "FiniteCoreGraphCollapse", "FiniteKinkCoreRange",
    "FiniteKinkIntervalQuotient", "FiniteKinkParentReplacement", "FiniteParentTraceHomotopy",
    "FiniteChildrenCollarAbsorption", "FiniteChildrenCylinderComparison", "SpanParentHomeomorph",
    "HomotopicParentAttachment", "HomotopicChildAttachment", "FiniteChildTraceHomotopy",
    "FiniteAttachmentNormalization", "FiniteCorrectedOuterMark",
    "Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment",
]
trace_pins = {}
rows = []
for short in modules:
    name = "Poincare4D." + short
    obj = selected(name).resolve()
    trace = obj.with_suffix(".trace")
    data = json.loads(trace.read_text())
    log = data["log"][0]["message"]
    assert config["lean"] in log
    source = Path(re.search(r" (/\S*\.lean) -o ", log)[1])
    assert sha(source) == hashlib.sha256(
        read_git("stable435/formal/" + name.replace(".", "/") + ".lean")).hexdigest()
    source_hash = next(value for label, value in data["inputs"] if str(source) in label)
    object_hash = data["outputs"]["o"][0].split(".")[0]
    rows.append("(" + ", ".join(map(json.dumps, [str(source), source_hash, str(obj), object_hash, name])) + ")")
    trace_pins[name] = dict(source=str(source), source_sha256=sha(source), object=str(obj),
                            object_sha256=sha(obj), trace=str(trace), trace_sha256=sha(trace))

probe = scope / "dev/ActualUpperGraphLakeHashes.lean"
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
(scope / "environment/dependencies.json").write_text(json.dumps(dict(
    base=base, environment_sha256=sha(environment), toolchain=version,
    toolchain_sha256=sha(config["lean"]), prior_manifest_sha256=sha(dep), direct=direct,
    stable435=trace_pins, trace_probe_source_sha256=sha(probe)), indent=2) + "\n")
print(f"Verified {len(direct)} branch receipts and {len(trace_pins)} stable435 source/object bindings.")
