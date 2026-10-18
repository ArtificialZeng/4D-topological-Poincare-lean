"""Recheck one frozen research module and all its explicit public declarations.

Arguments: source (workspace-relative), namespace, expected public count,
author hash manifest (workspace-relative), dedicated review output directory.
The source is elaborated directly twice, independently of its author's object.
"""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys

root = Path(__file__).resolve().parent.parent
relative, namespace, requested, manifest, destination = sys.argv[1:]
source = root / relative
review = root / destination
review.mkdir(parents=True, exist_ok=True)
expected = json.loads((root / manifest).read_text())
def hashes():
    return {name: hashlib.sha256((root / name).read_bytes()).hexdigest() for name in expected}
before = hashes()
assert before == expected
assert before[relative] == hashlib.sha256(source.read_bytes()).hexdigest()
code = source.read_text()
spec = importlib.util.spec_from_file_location("mainverify", root / "research/build435stable/verify-current.py")
mainverify = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mainverify)
assert not re.search(r"\b(?:sorry|admit|axiom|sorryAx)\b", mainverify.without_comments(code))
names = re.findall(r"^(?:@\[[^\n]*\]\s*)?(?:theorem|lemma|def|abbrev|instance)\s+(\w+)", code, re.M)
assert len(names) == int(requested) and len(set(names)) == len(names)
audit = review / "AxiomAudit.lean"
audit.write_text(code + "\n" + "".join("#print axioms " + namespace + "." + name + "\n" for name in names))
binary = root / "toolchains/lean-4.35.0-darwin_aarch64/bin"
env = os.environ.copy()
env["PATH"] = str(binary) + os.pathsep + env["PATH"]
runs = []
for stage, args in [("source", ["--root=" + str(source.parent), str(source), "-o", str(review / source.with_suffix(".olean").name)]),
                    ("axioms", [str(audit)])]:
    command = [str(binary / "lake"), "env", "lean", "-DautoImplicit=false"] + args
    result = subprocess.run(command, cwd=root / "stable435/formal", env=env, capture_output=True, text=True)
    output = result.stdout + result.stderr
    (review / (stage + ".log")).write_text(output)
    runs.append({"stage": stage, "command": command, "exit_code": result.returncode,
                 "warnings": output.count("warning:")})
    print(stage, result.returncode, flush=True)
    if result.returncode or (stage == "source" and output):
        print(output)
        raise SystemExit(1)
output = (review / "axioms.log").read_text()
count = len(re.findall(r"^'[^']+' (?:depends on axioms:|does not depend on any axioms)", output, re.M))
axioms = sorted({a.strip() for block in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
                 for a in block.split(",") if a.strip()})
after = hashes()
ok = count == len(names) and set(axioms) <= mainverify.ALLOWED and before == after and all(r["warnings"] == 0 for r in runs)
report = {"status": "pass" if ok else "fail", "source": relative, "sha256": before[relative],
          "public_count": len(names), "axiom_query_count": count, "axioms": axioms,
          "runs": runs, "hash_count": len(after), "hashes_unchanged": before == after,
          "public_names": names, "fresh_independent_object": True}
(review / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({k: v for k, v in report.items() if k != "runs"}, indent=2))
raise SystemExit(0 if ok else 1)
