#!/usr/bin/env python3
"""Bind the additional exact one-kink detector imports to their producer artifacts."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

scope = Path(__file__).resolve().parent.parent
integration = "faa913d820278ef089e6c046d6f9da84246b793c"
manifest_path = "coord/milestones/L2-ACTUAL-MERIDIAN-CHARACTER-20261021/SOURCE_IMPORTS.json"


def from_git(path):
    return subprocess.check_output(["git", "show", f"{integration}:{path}"], cwd=scope)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    return digest(path.read_bytes())


accepted = {x["module"]: x for x in json.loads(from_git(manifest_path))}
binding = []
for row in (scope / "dev/probe/one-kink-suppliers.txt").read_text().splitlines():
    module, alias = row.split(maxsplit=1)
    assert re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", module)
    obj = Path(alias).resolve()
    producer = obj.parent.parent
    source = next(p for p in (producer / "source" / f"{module}.lean",
                              producer / f"{module}.lean") if p.is_file())
    candidates = sorted(p for d in ("build", "receipts") for p in
                        (producer / d).glob(f"{module}-*.json"))
    sh = file_hash(source)
    oh = file_hash(obj)
    entry = None
    for receipt in reversed(candidates):
        record = json.loads(receipt.read_text())
        if record.get("exit_code") != 0:
            continue
        if record.get("source_sha256", record.get("source_sha256_before")) != sh:
            continue
        if record.get("source_sha256_after") != sh:
            continue
        command = record["command"]
        out = record.get("olean_path", record.get("output_object"))
        if out is None:
            out = command[command.index("-o") + 1]
        if (Path(record["cwd"]) / out).resolve() != obj:
            continue
        output_hash = record.get("olean_sha256", record.get("output_sha256"))
        if output_hash is not None:
            assert output_hash == oh, module
        entry = dict(module=module, source=str(source), source_sha256=sh,
                     olean=str(obj), olean_sha256=oh, receipt=str(receipt),
                     object_hash_in_receipt=output_hash is not None)
        break
    assert entry is not None, module
    if module in accepted:
        supplier = accepted[module]
        assert digest(from_git(supplier["path"])) == sh == supplier["sha256"], module
        entry["integration"] = integration
    binding.append(entry)
assert len(binding) == 21, len(binding)
if "--bind" in sys.argv:
    for item in binding:
        link = scope / "objects" / (item["module"] + ".olean")
        obj = Path(item["olean"])
        if not link.is_symlink():
            link.symlink_to(obj)
        assert link.resolve() == obj
(scope / "environment/one-kink-supplier-bindings.json").write_text(json.dumps(binding, indent=2)+"\n")
print(f"Verified {len(binding)} one-kink dependency bindings")
