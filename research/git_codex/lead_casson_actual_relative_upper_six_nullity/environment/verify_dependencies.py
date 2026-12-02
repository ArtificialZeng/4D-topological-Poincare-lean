#!/usr/bin/env python3
"""Bind the reviewed upper components and the original corrected-attachment results."""
import hashlib
import json
from pathlib import Path
import subprocess

scope = Path(__file__).resolve().parents[1]
worktree = scope.parents[2]
base = "eab94c7e7d979fdf227e411b6bd40b56b0a5f175"
review = "40ec8c2012"
previous = scope.parent / "lead_casson_actual_corrected_frontier_nullity"
upper = worktree.parent / "integration/research/git_codex/lead_casson_actual_mitosis_upper_components"
environment = scope / "environment/environment.json"
config = json.loads(environment.read_text())
prior_env = previous / "environment/environment.json"
old = json.loads(prior_env.read_text())
review_env = json.loads((upper / "environment/environment.json").read_text())
paths = [Path(path) for path in config["LEAN_PATH"].split(":")]
assert paths == [scope / "objects", upper / "objects", *map(Path, old["LEAN_PATH"].split(":"))]
for key in config:
    if key != "LEAN_PATH":
        assert config[key] == old[key] == review_env[key]

def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def git_read(path, revision):
    rel = Path(*path.relative_to(worktree.parent).parts[1:])
    return subprocess.check_output(["git", "show", f"{revision}:{rel}"], cwd=worktree)

def selected(name):
    rel = Path(name.replace(".", "/") + ".olean")
    return next(path / rel for path in paths if (path / rel).is_file())

frontier_pins = previous / "environment/dependencies.json"
upper_pins = upper / "environment/dependencies.json"
for p, rev in [(prior_env, base), (frontier_pins, base), (upper_pins, review)]:
    assert p.read_bytes() == git_read(p, rev)
frontier = json.loads(frontier_pins.read_text())
assert frontier["environment_sha256"] == sha(prior_env)

for name, item in (frontier["direct"] | frontier["stable435"]).items():
    assert selected(name).resolve() == Path(item["object"]).resolve()
    for key in ("source", "object", "receipt", "trace"):
        if key in item:
            assert sha(item[key]) == item[key + "_sha256"], (name, key)

reviewed = json.loads(upper_pins.read_text())["bindings"]
for item in reviewed:
    name = item["module"]
    assert selected(name).resolve() == Path(item["canonical_object"]).resolve()
    assert sha(item["source"]) == item["source_sha256"]
    assert sha(selected(name)) == item["olean_sha256"]
    if "build_source" in item:
        assert sha(item["build_source"]) == item["source_sha256"]
    for key in ("receipt", "lake_trace"):
        if key in item:
            assert sha(item[key]) == item[key + "_sha256"]

pins = {}
for package, revision, modules, index in [
    (previous, base, ["ActualCorrectedFrontierNullity", "ActualCorrectedStageAdjunction",
                     "ActualCorrectedStageKill"], 1),
    (upper, review, ["ActualMitosisUpperComponents", "ActualMitosisUpperPaths"], 2),
]:
    for name in modules:
        source = package / f"source/{name}.lean"
        receipt = package / f"build/{name}-{index:03}.json"
        data = json.loads(receipt.read_text())
        obj = selected(name)
        assert source.read_bytes() == git_read(source, revision)
        assert receipt.read_bytes() == git_read(receipt, revision)
        assert data["command"][0] == config["lean"] and data["exit_code"] == 0
        assert Path(data["command"][-1]).resolve() == obj.resolve()
        assert sha(source) == data["source_sha256"] == sha(receipt.with_suffix(".source.lean.txt"))
        assert sha(obj) == data["olean_sha256"]
        pins[name] = dict(commit=revision, source=str(source), source_sha256=sha(source),
                          object=str(obj), object_sha256=sha(obj), receipt=str(receipt),
                          receipt_sha256=sha(receipt))

version = subprocess.check_output([config["lean"], "--version"], text=True).strip()
assert "version 4.35.0," in version
result = dict(base=base, toolchain=version, toolchain_sha256=sha(config["lean"]),
              environment_sha256=sha(environment), previous_pins_sha256=sha(frontier_pins),
              reviewed_pins_sha256=sha(upper_pins), direct=pins)
(scope / "environment/dependencies.json").write_text(json.dumps(result, indent=2) + "\n")
print(f"Verified {len(pins)} direct packet receipts and {len(reviewed)} reviewed source bindings "
      f"alongside {len(frontier['direct']) + len(frontier['stable435'])} corrected-stage bindings.")
