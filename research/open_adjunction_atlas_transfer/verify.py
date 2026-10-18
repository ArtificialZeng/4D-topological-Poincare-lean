"""Fresh source and every-public-declaration audit of the atlas transfer."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import re
import subprocess

study = Path(__file__).resolve().parent
root = study.parents[1]
source = study / "OpenAdjunctionAtlasTransfer.lean"
code = source.read_text()
names = re.findall(r"^(?:@\[[^\n]*\]\s*)?(?:theorem|def|abbrev)\s+(\w+)", code, re.M)
assert len(names) == len(set(names)) == 9
spec = importlib.util.spec_from_file_location("mainverify", root / "research/build435stable/verify-current.py")
mainverify = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mainverify)
assert not re.search(r"\b(?:sorry|admit|axiom|sorryAx)\b", mainverify.without_comments(code))
baseline = json.loads((root / "research/build435stable/main-verification.json").read_text())
assert baseline["verification_passed"] and baseline["module_count"] == 176
expected = dict(baseline["sources"])
expected[str(source.relative_to(root))] = hashlib.sha256(source.read_bytes()).hexdigest()
def hashes():
    return {name: hashlib.sha256((root / name).read_bytes()).hexdigest() for name in expected}
before = hashes()
assert before == expected
audit = study / "AxiomAudit.lean"
audit.write_text(code + "\n" + "".join(
    "#print axioms Poincare4D.OpenAdjunctionAtlasTransfer." + name + "\n" for name in names))
binary = root / "toolchains/lean-4.35.0-darwin_aarch64/bin"
env = os.environ.copy()
env["PATH"] = str(binary) + os.pathsep + env["PATH"]
runs = []
for stage, args in (("source", [str(source), "-o", str(source.with_suffix(".olean"))]),
                    ("axioms", [str(audit)])):
    cmd = [str(binary / "lake"), "env", "lean", "--root=" + str(study), "-DautoImplicit=false"] + args
    result = subprocess.run(cmd, cwd=root / "stable435/formal", env=env, text=True, capture_output=True)
    output = result.stdout + result.stderr
    (study / (stage + ".log")).write_text(output)
    runs.append({"stage": stage, "command": cmd, "exit_code": result.returncode,
                 "warnings": output.count("warning:")})
    print(stage, result.returncode, flush=True)
    if result.returncode or (stage == "source" and output):
        print(output)
        raise SystemExit(1)
output = (study / "axioms.log").read_text()
count = len(re.findall(r"^'[^']+' (?:depends on axioms:|does not depend on any axioms)", output, re.M))
axioms = sorted({a.strip() for block in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
                 for a in block.split(",") if a.strip()})
after = hashes()
ok = count == len(names) and set(axioms) <= mainverify.ALLOWED and before == after and all(
    run["warnings"] == 0 for run in runs)
report = {"status": "pass" if ok else "fail", "source": str(source.relative_to(root)),
          "sha256": before[str(source.relative_to(root))], "public_names": names,
          "public_count": len(names), "axiom_query_count": count, "axioms": axioms,
          "runs": runs, "source_hashes": after, "hash_count": len(after),
          "hashes_unchanged": before == after,
          "scope": "Derived actual H4 chart transfer between ordinary adjunctions through a shared open parent piece; target charts/coverage are not inputs."}
(study / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({k: v for k, v in report.items() if k not in ["source_hashes", "runs"]}, indent=2))
raise SystemExit(0 if ok else 1)
