"""Compile the actual comparison consumer, reusing existing objects read-only."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import os
import subprocess
import time

work = Path(__file__).resolve().parent
root = work.parent
objects = work / "objects"
objects.mkdir(exist_ok=True)
banks = [
    root / "build-parameter-support/objects",
    root / "build-mapping-parameters/objects",
    root / "build-ihom-homotopy/objects",
    root / "build-point/objects",
    root / "build-homotopy/objects",
    root / "build-exact-edge/objects",
    root / "build-single-edge/objects",
    root / "build-kan-path/objects",
    root / "groupoid-build",
]
for bank in banks:
    for source in bank.rglob("*"):
        if not (".olean" in source.name or source.name.endswith(".ir.sig") or
                source.suffix in {".ir", ".ilean"}):
            continue
        if not source.is_file():
            continue
        dest = objects / source.relative_to(bank)
        if not dest.exists() and not dest.is_symlink():
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.symlink_to(source.resolve())
for name, source in {
    "KanPointComparison.olean": root / "build-point/KanPointComparison.olean",
}.items():
    dest = objects / name
    if not dest.exists():
        dest.symlink_to(source.resolve(strict=True))

tool = json.loads((root / "build-parameter-support/environment.json").read_text())["tool"]
source = root / "GeneralComparison.lean"
command = [tool, "-DautoImplicit=false", "--root=" + str(root), str(source),
           "-o", str(objects / "GeneralComparison.olean")]
env = os.environ.copy()
env["LEAN_PATH"] = str(Path(tool).parent.parent / "lib/lean") + os.pathsep + str(objects)
number = len(list(work.glob("run-*.json"))) + 1
log = work / f"run-{number:02}.log"
start = time.monotonic()
result = subprocess.run(command, cwd=root, env=env, capture_output=True, text=True, timeout=180)
log.write_text(result.stdout + result.stderr)
receipt = {
    "command": command, "cwd": str(root), "LEAN_PATH": env["LEAN_PATH"],
    "at": datetime.now(timezone.utc).isoformat(),
    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    "exit_code": result.returncode, "seconds": time.monotonic() - start,
    "log": str(log), "read_only_object_banks": list(map(str, banks)),
    "purpose": "actual arbitrary-parameter comparison consumer build",
    "shared_cache_mutation": False,
}
(work / f"run-{number:02}.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, indent=2))
print(result.stdout + result.stderr)
raise SystemExit(result.returncode)
