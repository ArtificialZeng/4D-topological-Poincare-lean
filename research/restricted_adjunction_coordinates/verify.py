"""Fresh official Lean checks for the restricted adjunction comparison."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import time

study = Path(__file__).resolve().parent
root = study.parents[1]
source = study / "RestrictedAdjunctionCoordinates.lean"
spec = importlib.util.spec_from_file_location("mainverify", root / "research/build435stable/verify-current.py")
mainverify = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mainverify)
code = source.read_text()
names = re.findall(r"^(?:@\[[^\n]*\]\s*)?(?:theorem|def)\s+(\w+)", code, re.M)
assert len(names) == len(set(names))
audit = study / "AxiomAudit.lean"
audit.write_text(code + "\n" + "".join(
    "#print axioms Poincare4D.RestrictedAdjunctionCoordinates." + name + "\n"
    for name in names))
binary = root / "toolchains/lean-4.35.0-darwin_aarch64/bin"
env = os.environ.copy()
env["PATH"] = str(binary) + os.pathsep + env["PATH"]
dependency = root / "stable435/differential-geometry/DifferentialGeometry/Topology/Manifold/Attachment/AdjunctionSeparation.lean"
paths = [source, dependency]
hashes = {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
runs = []
for stage, args in (("source", [str(source), "-o", str(source.with_suffix(".olean"))]),
                    ("axioms", [str(audit)])):
    start = time.monotonic()
    result = subprocess.run([str(binary / "lake"), "env", "lean", "--root=" + str(study),
                             "-DautoImplicit=false"] + args,
                            cwd=root / "stable435/formal", env=env, text=True, capture_output=True)
    output = result.stdout + result.stderr
    (study / (stage + ".log")).write_text(output)
    runs.append({"stage": stage, "exit_code": result.returncode,
                 "seconds": round(time.monotonic() - start, 2),
                 "warnings": len(re.findall("warning:", output))})
    print(stage, result.returncode, flush=True)
    if result.returncode:
        print(output)
        raise SystemExit(result.returncode)
output = (study / "axioms.log").read_text()
axioms = sorted({a.strip() for block in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
                 for a in block.split(",") if a.strip()})
count = len(re.findall(r"^'[^']+' (?:depends on axioms:|does not depend on any axioms)", output, re.M))
forbidden = re.findall(r"\b(?:sorry|admit|axiom|sorryAx)\b", mainverify.without_comments(code))
unchanged = all(hashlib.sha256(p.read_bytes()).hexdigest() == hashes[str(p.relative_to(root))] for p in paths)
ok = count == len(names) and set(axioms) <= mainverify.ALLOWED and not forbidden and unchanged and all(
    r["warnings"] == 0 for r in runs)
report = {"status": "pass" if ok else "fail", "source": str(source.relative_to(root)),
          "sha256": hashes[str(source.relative_to(root))], "public_names": names,
          "public_count": len(names), "query_count": count, "axioms": axioms,
          "runs": runs, "forbidden_tokens": forbidden, "source_hashes": hashes,
          "hashes_unchanged": unchanged,
          "scope": "Restricted open adjunction map, injectivity, saturation, open embedding and range homeomorphism; explicit trace lifting hypotheses, no manifold premise."}
(study / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
raise SystemExit(0 if ok else 1)
