"""Root review: rebuild each frozen source into independent object files."""
from pathlib import Path
import hashlib
import importlib.util
import json
import os
import re
import subprocess

review = Path(__file__).resolve().parent
study = review.parent
root = study.parents[1]
author = json.loads((study / "evidence/verification.json").read_text())
files = [root / x for x in author["source_hashes"]]
recorded = json.loads((study / "evidence/source-hashes-after.json").read_text())
def hashes():
    return {p: hashlib.sha256((root / p).read_bytes()).hexdigest() for p in recorded}
before = hashes()
assert before == recorded, "A frozen author dependency has changed"
spec = importlib.util.spec_from_file_location("mainverify", root / "research/build435stable/verify-current.py")
mainverify = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mainverify)
decls = []
for source in files:
    code = source.read_text()
    assert not re.search(r"\b(?:sorry|admit|axiom|sorryAx)\b", mainverify.without_comments(code))
    namespace = ""
    for line in code.splitlines():
        if m := re.match(r"namespace (\S+)", line):
            namespace = m.group(1)
        if m := re.match(r"(?:@\[[^]]*\]\s*)?(?:noncomputable )?(?:def|abbrev|theorem|lemma|instance)\s+(\w+)", line):
            decls.append(namespace + "." + m.group(1))
assert len(decls) == author["public_declarations"] == 14
audit = review / "AxiomAudit.lean"
audit.write_text("import ActualAttachmentAtlas\n\n" + "".join("#print axioms " + d + "\n" for d in decls))
search = [review, study] + [root / "research" / name for name in ['actual_attachment_edge', 'actual_attachment_interior', 'actual_attachment_offtrace', 'attachment_manifold_route', 'attachment_interior_model', 'attachment_edge_atlas', 'restricted_adjunction_coordinates', 'plumbing_corner', 'plumbing_outer_faces', 'compact_plumbing_manifold', 'compact_atlas_models', 'halfspace_collar', 'compact_collar_atlas', 'compact_plumbing_atlas']]
binary = root / "toolchains/lean-4.35.0-darwin_aarch64/bin"
env = os.environ.copy()
env["LEAN_PATH"] = ":".join(map(str, search))
env["PATH"] = str(binary) + os.pathsep + env["PATH"]
runs = []
for source in files:
    args = [str(binary / "lake"), "env", "lean", "--root=" + str(study),
            "-DautoImplicit=false", str(source), "-o", str(review / (source.stem + ".olean"))]
    result = subprocess.run(args, cwd=root / "stable435/formal", env=env, capture_output=True, text=True)
    output = result.stdout + result.stderr
    (review / (source.stem + ".log")).write_text(output)
    runs.append({"source": str(source.relative_to(root)), "command": args,
                 "exit_code": result.returncode, "diagnostic_bytes": len(output.encode())})
    print(source.stem, result.returncode, flush=True)
    if result.returncode or output:
        print(output)
        raise SystemExit(1)
args = [str(binary / "lake"), "env", "lean", "-DautoImplicit=false", str(audit)]
result = subprocess.run(args, cwd=root / "stable435/formal", env=env, capture_output=True, text=True)
output = result.stdout + result.stderr
(review / "axioms.log").write_text(output)
count = len(re.findall(r"^'[^']+' (?:depends on axioms:|does not depend on any axioms)", output, re.M))
axioms = sorted({a.strip() for block in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
                 for a in block.split(",") if a.strip()})
after = hashes()
ok = result.returncode == 0 and count == len(decls) and set(axioms) <= mainverify.ALLOWED and before == after
report = {"status": "pass" if ok else "fail", "reviewer": "root",
          "source_builds": runs, "axiom_exit_code": result.returncode,
          "public_query_count": count, "axioms": axioms,
          "transitive_source_count": len(before), "hashes_unchanged": before == after,
          "source_hashes": author["source_hashes"], "fresh_independent_object_files": True}
(review / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({k: v for k, v in report.items() if k != "source_builds"}, indent=2))
raise SystemExit(0 if ok else 1)
