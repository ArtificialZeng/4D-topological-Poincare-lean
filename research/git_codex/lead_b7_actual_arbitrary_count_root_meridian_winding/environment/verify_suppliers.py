#!/usr/bin/env python3
"""Bind this scope's imports to the accepted B7 source and compiler evidence."""
import hashlib
import json
from pathlib import Path
import subprocess

scope = Path(__file__).resolve().parent.parent
checkout = scope.parents[2]
prior = scope.parent / "lead_b7_actual_positive_kink_child_meridian"
commit = "7b9552f94da8b95a5df318d144353677c85747b6"
config = json.loads((scope / "environment/environment.json").read_text())
dirs = tuple(Path(x) for x in config["LEAN_PATH"].split(":"))


def accepted(path):
    return subprocess.check_output(
        ["git", "show", f"{commit}:{path.relative_to(checkout)}"], cwd=scope
    )


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(path):
    return sha(path.read_bytes())


def resolve(module):
    name = Path(*module.split(".")).with_suffix(".olean")
    return next(p / name for p in dirs if (p / name).is_file())


def accepted_manifest(filename):
    path = prior / "environment" / filename
    body = accepted(path)
    assert path.read_bytes() == body, filename
    return json.loads(body)


evidence = []
for entry in accepted_manifest("owned-bindings.json"):
    module = entry["module"]
    src = prior / "source" / f"{module}.lean"
    obj = resolve(module)
    receipt_path = Path(entry["receipt"])
    receipt_body = accepted(receipt_path)
    assert receipt_path.read_bytes() == receipt_body
    receipt = json.loads(receipt_body)
    assert receipt["exit_code"] == 0 and receipt["watchdog_kill"] is None
    assert 0 < receipt["peak_rss_kb"] <= 8 * 1048576 and entry["seconds"] <= 240
    assert config["lean"] == receipt["command"][0]
    assert "-DmaxHeartbeats=8000000" in receipt["command"]
    assert digest(Path(receipt["environment"])) == receipt["environment_sha256"]
    snapshot = Path(receipt["source_snapshot"])
    assert digest(src) == sha(accepted(src)) == digest(snapshot) == sha(accepted(snapshot))
    assert receipt["source_sha256"] == receipt["source_sha256_after"] == digest(src) == entry["source_sha256"]
    assert obj.resolve() == Path(receipt["olean_path"]).resolve()
    assert digest(obj) == entry["output_sha256"] == receipt["olean_sha256"]
    assert digest(Path(receipt["log_path"])) == receipt["log_sha256"]
    evidence.append(dict(module=module, integration=commit, receipt=str(receipt_path),
                         source=str(src), source_sha256=digest(src), olean=str(obj),
                         olean_sha256=digest(obj)))

for manifest in ("supplier-bindings.json", "one-kink-supplier-bindings.json"):
    for entry in accepted_manifest(manifest):
        source = Path(entry["source"])
        obj = resolve(entry["module"])
        assert Path(entry["olean"]).resolve() == obj.resolve(), entry["module"]
        assert digest(source) == entry["source_sha256"], entry["module"]
        assert digest(obj) == entry["olean_sha256"], entry["module"]
        assert Path(entry["receipt"]).is_file(), entry["module"]
        evidence.append(dict(entry, resolved_olean=str(obj), prior_manifest=manifest))

(scope / "environment/supplier-bindings.json").write_text(json.dumps(evidence, indent=2) + "\n")
print(f"Verified {len(evidence)} accepted supplier resolutions")
