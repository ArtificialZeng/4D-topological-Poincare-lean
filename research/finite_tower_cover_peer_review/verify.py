"""Root's independent fresh checks for four other-authored frozen sources."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import re
import subprocess

review = Path(__file__).resolve().parent
root = review.parents[1]
child = root / "research/finite_tower_open_child"
atlas = root / "research/finite_actual_tower_atlas"
cover = root / "research/puncture_numerable_cover"
files = [child / "LastChildOpen.lean", atlas / "FiniteTowerAtlas.lean",
         cover / "CountableChartBallCover.lean", cover / "NumerableChartBallCover.lean"]
expected = {}
for study in [child, atlas]:
    expected.update(json.loads((study / "evidence/source-hashes-after.json").read_text()))
expected.update(json.loads((cover / "evidence/verification.json").read_text())["hashes"])
def hashes():
    return {name: hashlib.sha256((root / name).read_bytes()).hexdigest() for name in expected}
before = hashes()
assert before == expected
spec = importlib.util.spec_from_file_location("mainverify", root / "research/build435stable/verify-current.py")
mainverify = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mainverify)
declarations = []
by_file = {}
for source in files:
    code = source.read_text()
    assert not re.search(r"\b(?:sorry|admit|axiom|sorryAx)\b", mainverify.without_comments(code))
    namespace = ""
    names = []
    for line in code.splitlines():
        if match := re.match(r"namespace (\S+)", line):
            namespace = match.group(1)
        if match := re.match(r"(?:@\[[^]]*\]\s*)?(?:def|abbrev|theorem|lemma)\s+(\w+)", line):
            names.append(namespace + "." + match.group(1))
    declarations.extend(names)
    by_file[source.name] = names
assert len(declarations) == 39 and len(set(declarations)) == 39
audit = review / "AxiomAudit.lean"
audit.write_text("import FiniteTowerAtlas\nimport NumerableChartBallCover\n\n" +
                 "".join("#print axioms " + name + "\n" for name in declarations))
binary = root / "toolchains/lean-4.35.0-darwin_aarch64/bin"
env = os.environ.copy()
env["PATH"] = str(binary) + os.pathsep + env["PATH"]
env["LEAN_PATH"] = ":".join(map(str, [review, child, atlas, cover,
                                       root / "research/open_adjunction_atlas_transfer"]))
runs = []
for source in files:
    command = [str(binary / "lake"), "env", "lean", "--root=" + str(source.parent),
               "-DautoImplicit=false", str(source), "-o", str(review / (source.stem + ".olean"))]
    result = subprocess.run(command, cwd=root / "stable435/formal", env=env, text=True, capture_output=True)
    output = result.stdout + result.stderr
    (review / (source.stem + ".log")).write_text(output)
    runs.append({"source": str(source.relative_to(root)), "command": command,
                 "exit_code": result.returncode, "diagnostic_bytes": len(output.encode())})
    print(source.stem, result.returncode, flush=True)
    if result.returncode or output:
        print(output)
        raise SystemExit(1)
command = [str(binary / "lake"), "env", "lean", "-DautoImplicit=false", str(audit)]
result = subprocess.run(command, cwd=root / "stable435/formal", env=env, text=True, capture_output=True)
output = result.stdout + result.stderr
(review / "axioms.log").write_text(output)
count = len(re.findall(r"^'[^']+' (?:depends on axioms:|does not depend on any axioms)", output, re.M))
axioms = sorted({a.strip() for block in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
                 for a in block.split(",") if a.strip()})
after = hashes()
ok = result.returncode == 0 and count == len(declarations) and set(axioms) <= mainverify.ALLOWED and before == after
report = {"status": "pass" if ok else "fail", "reviewer": "root", "source_builds": runs,
          "axiom_exit_code": result.returncode, "public_query_count": count, "axioms": axioms,
          "public_by_file": by_file, "transitive_hash_count": len(before),
          "hashes_unchanged": before == after,
          "source_hashes": {str(source.relative_to(root)): after[str(source.relative_to(root))] for source in files},
          "fresh_independent_objects": True}
(review / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({key: value for key, value in report.items() if key not in ["source_builds", "public_by_file"]}, indent=2))
raise SystemExit(0 if ok else 1)
