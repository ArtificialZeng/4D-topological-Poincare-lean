#!/usr/bin/env python3
"""Verify the accepted dependency closure and bind the literal atlas suppliers."""
import hashlib
import json
from pathlib import Path
import subprocess

scope = Path(__file__).resolve().parents[1]
worktree = scope.parents[2]
base = "1017ad39d76c8f69ff833708f4caaaea56103a8a"
prior = scope.parent / "lead_casson_actual_sb_defining_data"
prior_manifest = prior / "environment/dependencies.json"
prior_environment = prior / "environment/environment.json"
environment = scope / "environment/environment.json"
config = json.loads(environment.read_text())
prior_config = json.loads(prior_environment.read_text())
assert config["LEAN_PATH"] == str(scope / "objects") + ":" + prior_config["LEAN_PATH"]
assert all(config[key] == prior_config[key] for key in config if key != "LEAN_PATH")
paths = [Path(p) for p in config["LEAN_PATH"].split(":")]

def digest(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def git_read(commit, rel):
    return subprocess.check_output(["git", "show", f"{commit}:{rel}"], cwd=worktree)

def selected_object(name):
    rel = Path(name.replace(".", "/") + ".olean")
    return next(p / rel for p in paths if (p / rel).is_file())

def check_source_in_base(source, revision=base):
    rel = Path(*source.relative_to(worktree.parent).parts[1:])
    assert Path(source).read_bytes() == git_read(revision, rel), (source, revision)
    return str(rel)

for file in [prior_manifest, prior_environment]:
    assert file.read_bytes() == git_read("376ff726a2", file.relative_to(worktree))

inherited = {r["module"]: r for r in json.loads(prior_manifest.read_text())}
for name, row in inherited.items():
    for key in ("source", "object", "receipt", "trace", "trace_probe"):
        if key in row:
            assert digest(row[key]) == row[key + "_sha256"], (name, key)
    assert selected_object(name).resolve() == Path(row["object"]).resolve(), name

explicit = {}
def bind(name, source, receipt, revision=base):
    obj = selected_object(name)
    data = json.loads(receipt.read_text())
    snapshot = receipt.with_suffix(".source.lean.txt")
    assert data["exit_code"] == 0
    assert Path(data["command"][0]).resolve() == Path(config["lean"]).resolve()
    assert Path(data["command"][-1]).resolve() == obj.resolve()
    assert digest(source) == data["source_sha256"] == digest(snapshot)
    assert digest(obj) == data["olean_sha256"]
    rel = check_source_in_base(source, revision)
    if revision != base:
        check_source_in_base(source)
    explicit[name] = dict(source=str(source), source_sha256=digest(source), git_path=rel,
                          git_commit=revision, receipt=str(receipt), receipt_sha256=digest(receipt),
                          object=str(obj), object_sha256=digest(obj))

for name in ("Nov18SmoothStageClosed", "SBA5R4Assembly", "SBA5R4Close3", "SBA5R4Statements",
             "SBA5BaseR3", "SBA5R3Halves", "SBA5R3ChildTransport", "SBA5TransportR2",
             "SBA5ResidualR2OpenCover", "SBA5AssemblyR2", "SBaseBlockChartsFamily",
             "SSRimRounding", "SSRimCharts", "SSLeafCrossing", "SSLeafFields", "CorrectedStageR3",
             "PlacementGeometryR3"):
    row = inherited[name]
    bind(name, Path(row["source"]), Path(row["receipt"]),
         "d358bad36d" if name == "Nov18SmoothStageClosed" else base)

for name in ("SmoothStageReduction", "SmoothStageTargets", "ChartFamily", "CanonCharts"):
    author = selected_object(name).resolve().parents[1]
    bind(name, author / f"source/{name}.lean", author / f"build/{name}-001.json")

for name in ("ActualSBDefiningData", "ActualSBDefiningTransport"):
    bind(name, prior / f"source/{name}.lean", prior / f"build/{name}-001.json", "376ff726a2")

version = subprocess.check_output([config["lean"], "--version"], text=True).strip()
assert "version 4.35.0," in version
result = dict(base=base, toolchain=version, toolchain_sha256=digest(config["lean"]),
              environment_sha256=digest(environment), inherited_manifest=str(prior_manifest),
              inherited_manifest_sha256=digest(prior_manifest), inherited_count=len(inherited),
              exact_suppliers=explicit)
(scope / "environment/dependencies.json").write_text(json.dumps(result, indent=2) + "\n")
print(f"Verified {len(inherited)} inherited pins and {len(explicit)} direct source/object receipts.")
