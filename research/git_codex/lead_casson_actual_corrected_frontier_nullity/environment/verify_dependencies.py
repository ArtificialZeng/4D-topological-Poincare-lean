#!/usr/bin/env python3
"""Bind the corrected carrier and canonical stable435 geometry and loop suppliers."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

scope = Path(__file__).resolve().parents[1]
worktree = scope.parents[2]
base = "653e3b9b204da0927ebd0da70f07e722241731ab"
stable = scope.parent / "lead_casson_actual_stable_stage_compat"
explicit = scope.parent / "lead_casson_actual_explicit_seam_atlas"
whole = scope.parent / "lead_casson_actual_whole_child_strict_nesting"
defining = scope.parent / "lead_casson_actual_sb_defining_data"
environment = scope / "environment/environment.json"
config = json.loads(environment.read_text())
prior_config = stable / "environment/environment.json"
old = json.loads(prior_config.read_text())
assert config["LEAN_PATH"] == str(scope / "objects") + ":" + old["LEAN_PATH"]
assert all(config[key] == old[key] for key in config if key != "LEAN_PATH")
roots = [Path(path) for path in config["LEAN_PATH"].split(":")]

def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def git_read(path, rev):
    rel = Path(*path.relative_to(worktree.parent).parts[1:])
    return subprocess.check_output(["git", "show", f"{rev}:{rel}"], cwd=worktree)

def selected(module):
    rel = Path(module.replace(".", "/") + ".olean")
    return next(path / rel for path in roots if (path / rel).is_file())

prior_pins = stable / "environment/dependencies.json"
for path in (prior_config, prior_pins):
    assert path.read_bytes() == git_read(path, "6a1aecb656")
record = json.loads(prior_pins.read_text())
assert record["environment_sha256"] == sha(prior_config)

inherited = defining / "environment/dependencies.json"
assert record["inherited_manifest_sha256"] == sha(inherited)
pins = json.loads(inherited.read_text())
for pin in pins:
    for key in ("source", "object", "receipt", "trace", "trace_probe"):
        if key in pin:
            assert sha(pin[key]) == pin[key + "_sha256"], (pin["module"], key)
    assert Path(pin["object"]).resolve() == selected(pin["module"]).resolve()

literal = explicit / "environment/dependencies.json"
assert record["explicit_manifest_sha256"] == sha(literal)
for name, pin in json.loads(literal.read_text())["exact_suppliers"].items():
    for key in ("source", "object", "receipt"):
        assert sha(pin[key]) == pin[key + "_sha256"], (name, key)
    assert Path(pin["object"]).resolve() == selected(name).resolve()

for name, pin in record["suppliers"].items():
    for key in ("source", "object", "receipt"):
        assert sha(pin[key]) == pin[key + "_sha256"], (name, key)
    assert Path(pin["object"]).resolve() == selected(name).resolve()

direct = {}
for pkg, rev, modules in [
    (stable, "6a1aecb65639397963d677d21b34149fc5fc3183", ["ActualExplicitDefining"]),
    (whole, "2d2aa02044", ["ActualWholeChildNesting", "ActualWholeChildFiniteModel"]),
    (scope.parent / "lead_placement_contract_r3", base, ["CorrectedStageR3"]),
]:
    for name in modules:
        source = pkg / f"source/{name}.lean"
        receipt = pkg / f"build/{name}-001.json"
        obj = selected(name)
        data = json.loads(receipt.read_text())
        assert source.read_bytes() == git_read(source, rev)
        assert data["command"][0] == config["lean"] and data["exit_code"] == 0
        assert Path(data["command"][-1]).resolve() == obj.resolve()
        assert data["source_sha256"] == sha(source) == sha(receipt.with_suffix(".source.lean.txt"))
        assert data["olean_sha256"] == sha(obj)
        direct[name] = dict(commit=rev, source=str(source), source_sha256=sha(source),
                            object=str(obj), object_sha256=sha(obj), receipt=str(receipt),
                            receipt_sha256=sha(receipt))

tree = "Poincare4D.Freedman.Casson.TreeRealization."
modules = [
    tree + "ActualTreeRegions", tree + "ActualFiniteCaps", tree + "InfiniteCorrectedBlockCover",
    tree + "InfiniteCorrectedBlockRelation",
    "Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment",
    "Poincare4D.FiniteOuterCoordinates", "Poincare4D.FiniteCorrectedOuterMark",
    "Poincare4D.ExplicitFiniteGeneratorTubes", "Poincare4D.KinkyGeneratorFilling",
    "Poincare4D.FiniteTubeGeneratorHomotopy", "Poincare4D.FinitePositiveGenerators",
    "Poincare4D.FinitePinchedNullity", "Poincare4D.FiniteKinkAttachmentPaths",
    "Poincare4D.FiniteAdjunctionGroupGeneration", "Poincare4D.LoopMapTriviality",
]
trace_pins = {}
rows = []
for name in modules:
    obj = selected(name).resolve()
    trace = obj.with_suffix(".trace")
    data = json.loads(trace.read_text())
    log = data["log"][0]["message"]
    assert config["lean"] in log
    src = Path(re.search(r" (/\S*\.lean) -o ", log)[1])
    assert sha(src) == hashlib.sha256(subprocess.check_output(
        ["git", "show", f"{base}:stable435/formal/{name.replace('.', '/')}.lean"], cwd=worktree)).hexdigest()
    source_hash = next(value for label, value in data["inputs"] if str(src) in label)
    object_hash = data["outputs"]["o"][0].split(".")[0]
    rows.append("(" + ", ".join(map(json.dumps, [str(src), source_hash, str(obj), object_hash, name])) + ")")
    trace_pins[name] = dict(source=str(src), source_sha256=sha(src), object=str(obj),
                           object_sha256=sha(obj), trace=str(trace), trace_sha256=sha(trace))

probe = scope / "dev/ActualCorrectedFrontierLakeHashes.lean"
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
    toolchain_sha256=sha(config["lean"]), inherited_manifest_sha256=sha(inherited),
    prior_manifest_sha256=sha(prior_pins), direct=direct, stable435=trace_pins,
    trace_probe_source_sha256=sha(probe)
), indent=2) + "\n")
print(f"Verified {len(pins)} inherited pins, {len(direct)} direct receipts and {len(trace_pins)} stable435 trace bindings.")
