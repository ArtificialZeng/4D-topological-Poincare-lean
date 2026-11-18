#!/usr/bin/env python3
"""Bind the exact defining-record, explicit-atlas, and stable-locus suppliers."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

scope = Path(__file__).resolve().parents[1]
worktree = scope.parents[2]
base = "c2209f0c217e2856d307ac1b74b649b71d917c41"
explicit = scope.parent / "lead_casson_actual_explicit_seam_atlas"
defining = scope.parent / "lead_casson_actual_sb_defining_data"
retained = worktree.parent / "integration/research/git_codex/lead_casson_actual_retained_stable_cover"
environment = scope / "environment/environment.json"
config = json.loads(environment.read_text())
paths = [Path(path) for path in config["LEAN_PATH"].split(":")]
old = json.loads((explicit / "environment/environment.json").read_text())
assert paths == [scope / "objects", retained / "objects", *map(Path, old["LEAN_PATH"].split(":"))]
assert all(config[key] == old[key] for key in config if key != "LEAN_PATH")

def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def git_source(path, rev):
    rel = Path(*path.relative_to(worktree.parent).parts[1:])
    return subprocess.check_output(["git", "show", f"{rev}:{rel}"], cwd=worktree)

def object_path(module):
    rel = Path(module.replace(".", "/") + ".olean")
    return next(path / rel for path in paths if (path / rel).is_file())

prior = defining / "environment/dependencies.json"
assert prior.read_bytes() == git_source(prior, "376ff726a2")
inherited = json.loads(prior.read_text())
for pin in inherited:
    for key in ("source", "object", "receipt", "trace", "trace_probe"):
        if key in pin:
            assert sha(pin[key]) == pin[key + "_sha256"], (pin["module"], key)
    assert object_path(pin["module"]).resolve() == Path(pin["object"]).resolve()

seam_pins = explicit / "environment/dependencies.json"
assert seam_pins.read_bytes() == git_source(seam_pins, "8994923f7e")
seams = json.loads(seam_pins.read_text())["exact_suppliers"]
for name, pin in seams.items():
    for key in ("source", "object", "receipt"):
        assert sha(pin[key]) == pin[key + "_sha256"], (name, key)
    assert object_path(name).resolve() == Path(pin["object"]).resolve()

bound = {}
for pkg, revision, modules in [
    (explicit, "8994923f7ed14150c083dddbd59630dd9ad6582e",
     ["ActualExplicitSeamAtlas", "ActualSeamSuccessor", "ActualSeamChartOverlap"]),
    (retained, "588b68c54557dc0fc6da29d18bee5e201c3de7e0",
     ["ActualRetainedStableCover", "ActualRetainedQuotient", "ActualRetainedStableConsumer",
      "ActualRetainedStableBoundary"]),
    (defining, "376ff726a2", ["ActualSBDefiningTarget", "ActualSBDefiningTransport", "ActualSBDefiningData"]),
]:
    for name in modules:
        source = pkg / f"source/{name}.lean"
        receipt = pkg / f"build/{name}-001.json"
        obj = object_path(name)
        data = json.loads(receipt.read_text())
        assert source.read_bytes() == git_source(source, revision)
        assert receipt.read_bytes() == git_source(receipt, revision)
        assert data["command"][0] == config["lean"] and data["exit_code"] == 0 and data["guard"] is None
        assert Path(data["command"][-1]).resolve() == obj.resolve()
        assert data["source_sha256"] == sha(source) == sha(receipt.with_suffix(".source.lean.txt"))
        assert data["olean_sha256"] == sha(obj)
        bound[name] = dict(commit=revision, source=str(source), source_sha256=sha(source),
                           object=str(obj), object_sha256=sha(obj), receipt=str(receipt),
                           receipt_sha256=sha(receipt))

whole = scope.parent / "lead_casson_actual_whole_child_strict_nesting"
caps_module = "Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps"
caps = next(p for p in json.loads((whole / "environment/dependencies.json").read_text())
            if p["module"] == caps_module)
assert sha(caps["source"]) == caps["source_sha256"]
assert sha(object_path(caps_module)) == caps["object_sha256"]
assert sha(caps["lake_trace"]) == caps["lake_trace_sha256"]
assert sha(whole / caps["lake_hash_probe"]) == caps["lake_hash_probe_sha256"]

# The original level-set lemma is in the canonical stable435 Lake object.
cover_module = "Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockCover"
obj = object_path(cover_module).resolve()
trace = obj.with_suffix(".trace")
trace_data = json.loads(trace.read_text())
command = trace_data["log"][0]["message"]
source = Path(re.search(r" (/\S*/InfiniteCorrectedBlockCover.lean) -o ", command)[1])
source_hash = next(value for label, value in trace_data["inputs"] if str(source) in label)
object_hash = trace_data["outputs"]["o"][0].split(".")[0]
assert source.read_bytes() == subprocess.check_output(
    ["git", "show", f"{base}:stable435/formal/{cover_module.replace('.', '/')}.lean"], cwd=worktree)
probe = scope / "dev/ActualStableLakeHashes.lean"
probe.write_text(f"""import Lake.Build.Trace
#eval do
  let source ← Lake.computeTextFileHash {json.dumps(str(source))}
  let obj ← Lake.computeBinFileHash {json.dumps(str(obj))}
  unless toString source == "{source_hash}" && toString obj == "{object_hash}" do
    throw (IO.userError "stable435 source/object mismatch")
  IO.println "InfiniteCorrectedBlockCover source and object match the canonical Lake trace"
""")
subprocess.run(["python3", str(scope / "environment/build.py"), "probe", probe.stem], check=True)
version = subprocess.check_output([config["lean"], "--version"], text=True).strip()
assert "version 4.35.0," in version
result = dict(base=base, toolchain=version, toolchain_sha256=sha(config["lean"]),
              environment_sha256=sha(environment), inherited_manifest_sha256=sha(prior),
              inherited_count=len(inherited), explicit_manifest_sha256=sha(seam_pins),
              explicit_count=len(seams), suppliers=bound, caps=caps,
              cover=dict(source=str(source), source_sha256=sha(source),
                         object=str(obj), object_sha256=sha(obj), trace=str(trace), trace_sha256=sha(trace)))
(scope / "environment/dependencies.json").write_text(json.dumps(result, indent=2) + "\n")
print(f"Verified {len(inherited)} inherited pins, {len(seams)} explicit atlas supplier pins, "
      f"and {len(bound)} packet receipts, with the canonical caps and level-set sources.")
