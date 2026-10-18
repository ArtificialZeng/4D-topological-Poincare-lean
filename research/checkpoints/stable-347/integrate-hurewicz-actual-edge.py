"""One-time integration of the reviewed 157 -> 167 source batch.

Fails if any destination already exists. Existing proof bodies are untouched.
"""
from pathlib import Path
import hashlib
import json
import re
import shutil

root = Path(__file__).resolve().parents[2]
project = root / "stable435/formal"
canonical = project / "Poincare4D"
gate = root / "research/build435stable"
assert json.loads((root / "research/general_hurewicz_puncture_semantic/verification.json").read_text())["status"] == "pass"
assert json.loads((root / "research/restricted_adjunction_coordinates_peer_review/verification.json").read_text())["verification_passed"]
assert json.loads((root / "research/actual_attachment_edge/independent-review/verification.json").read_text())["status"] == "pass"
assert json.loads((root / "research/puncture_cw_bridge/independent-review/verification.json").read_text())["status"] == "pass"

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

original = {str(f.relative_to(project)): sha(f) for f in canonical.glob("*.lean")}
assert len(original) == 157
edge = root / "research/actual_attachment_edge"
edgeinfo = json.loads((edge / "evidence/verification.json").read_text())
helper = root / "research/restricted_adjunction_coordinates/RestrictedAdjunctionCoordinates.lean"
local = root / "research/puncture_cw_bridge/PunctureLocalPrerequisites.lean"
general = root / "research/general_hurewicz_puncture"
freeze = json.loads((general / "source-freeze.json").read_text())
local_sources = [helper] + [root / name for name in edgeinfo["source_hashes"]] + [local, general / "GeneralPunctureHomotopy.lean"]
assert len(local_sources) == 10
assert sha(helper) == "103ac71128015918e0e2ce730b02a4b163cd5ce2644c3bbd3894dbf16c85a0b9"
assert sha(local) == "c51c568f71c56fa2170ad4cd5d69aceb9ebbdd2c6e9447156dd27cc212d41b60"
assert all(sha(root / name) == digest for name, digest in edgeinfo["source_hashes"].items())
assert all(sha(general / name) == digest for name, digest in freeze["sha256"].items())
assert all(not (canonical / source.name).exists() for source in local_sources)
assert not (project / "PoincareLib").exists()
rewrite = {f.stem: "Poincare4D." + f.stem for f in local_sources}
rewrite.update({"OuterCornerChart": "Poincare4D.PlumbingOuterCornerCharts",
                "AdjunctionProduct": "Poincare4D.AttachmentAdjunctionProduct"})
records = []

def body(source):
    return "".join(line for line in source.splitlines(keepends=True) if not line.startswith("import "))

for source in local_sources:
    target = canonical / source.name
    code = source.read_text()
    new = re.sub(r"^import (\S+)$", lambda m: "import " + rewrite.get(m.group(1), m.group(1)), code, flags=re.M)
    assert body(code) == body(new)
    target.write_text(new)
    records.append({"research_source": str(source.relative_to(root)), "research_sha256": sha(source),
                    "canonical_source": str(target.relative_to(root)), "canonical_sha256": sha(target),
                    "proof_body_byte_identical": True})
for name, digest in freeze["sha256"].items():
    if not name.startswith("port/"):
        continue
    source = general / name
    target = project / name.removeprefix("port/")
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(source, target)
    records.append({"research_source": str(source.relative_to(root)), "research_sha256": digest,
                    "canonical_source": str(target.relative_to(root)), "canonical_sha256": sha(target),
                    "source_byte_identical": True})
assert len(list((project / "PoincareLib").rglob("*.lean"))) == 35
provenance = project / "third_party/PoincareLib"
provenance.mkdir(parents=True)
shutil.copytree(general / "provenance", provenance / "provenance")
for name in ["source-freeze.json", "source-manifest.json", "official435-port.patch", "README.md"]:
    shutil.copy2(general / name, provenance / name)
(project / "PoincareLib.lean").write_text(
    "import PoincareLib.Topology.Homotopy.Hurewicz.HurewiczInjectivity\n\n"
    "/-! Minimal imported Hurewicz closure. Exact upstream provenance, original\n"
    "notices, and compatibility changes are retained in third_party/PoincareLib. -/\n")
aggregate = project / "Poincare4D.lean"
aggregate.write_text(aggregate.read_text() + "".join("import Poincare4D." + f.stem + "\n" for f in local_sources))
queryfiles = [root / "research/restricted_adjunction_coordinates/AxiomAudit.lean",
              edge / "evidence/AxiomAudit.lean",
              root / "research/puncture_cw_bridge/independent-review/AxiomAudit.lean",
              general / "evidence/AxiomAudit.lean"]
audit = gate / "AxiomAudit.lean"
text = audit.read_text()
oldqueries = re.findall(r"^#print axioms (\S+)$", text, re.M)
additions = []
for path in queryfiles:
    additions.extend(re.findall(r"^#print axioms (\S+)$", path.read_text(), re.M))
assert len(oldqueries) == 3076 and len(additions) == 296
assert len(set(oldqueries + additions)) == 3372
audit.write_text(text + "\n" + "".join("#print axioms " + name + "\n" for name in additions))
assert all(sha(project / name) == digest for name, digest in original.items())
report = {"scope": "10 reviewed new local modules plus 35 minimal vendored reference modules; exact original theorem incomplete",
          "local_module_count_before": 157, "local_module_count_after": 167,
          "vendored_reference_modules": 35, "new_public_queries": 296,
          "total_public_queries_requested": 3372, "prior_157_sources_unchanged": True,
          "prior_source_sha256": original, "new_source_mapping": records,
          "reference_snapshot": freeze["snapshot"], "all_new_bodies_byte_identical": True,
          "review_evidence": ["research/general_hurewicz_puncture_semantic/verification.json",
                             "research/restricted_adjunction_coordinates_peer_review/verification.json",
                             "research/actual_attachment_edge/independent-review/verification.json",
                             "research/puncture_cw_bridge/independent-review/verification.json"],
          "full_original_theorem_proved": False, "submitted": False}
(gate / "hurewicz-actual-edge-integration.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({k: v for k, v in report.items() if k not in ["prior_source_sha256", "new_source_mapping"]}, indent=2))
