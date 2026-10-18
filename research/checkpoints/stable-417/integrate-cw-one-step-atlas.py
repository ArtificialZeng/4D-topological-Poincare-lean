"""One-time integration of the independently reviewed 167 -> 176 batch."""
from pathlib import Path
import hashlib
import json
import re
import shutil

root = Path(__file__).resolve().parents[2]
project = root / "stable435/formal"
canonical = project / "Poincare4D"
gate = root / "research/build435stable"
reviews = ["actual_attachment_interior/independent-review",
           "actual_attachment_offtrace/independent-review",
           "actual_attachment_atlas/independent-review",
           "cw_weak_contractibility_peer_review"]
for name in reviews:
    record = json.loads((root / "research" / name / "verification.json").read_text())
    assert record.get("status") == "pass" or record.get("verification_passed") is True

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

baseline = json.loads((gate / "main-verification.json").read_text())
assert baseline["verification_passed"] and baseline["module_count"] == 167
assert all(sha(root / name) == digest for name, digest in baseline["sources"].items())
original = {str(f.relative_to(project)): sha(f) for f in canonical.glob("*.lean")}
assert len(original) == 167
interior = root / "research/actual_attachment_interior"
offtrace = root / "research/actual_attachment_offtrace"
atlas = root / "research/actual_attachment_atlas"
cw = root / "research/cw_weak_contractibility"
local_sources = [interior / (name + ".lean") for name in
                 ["InteriorCollarCoordinates", "InteriorModelCoordinates", "ActualInteriorNeighborhood"]]
local_sources += [offtrace / (name + ".lean") for name in ["AdjunctionOffTrace", "ActualAttachmentOffTrace"]]
local_sources += [atlas / "ActualAttachmentAtlas.lean"]
local_sources += [cw / (name + ".lean") for name in ["CWLimitPasting", "CWNullHomotopy", "CWPunctureMaps"]]
assert len(local_sources) == 9
assert all(not (canonical / source.name).exists() for source in local_sources)
for study in [interior, atlas]:
    author = json.loads((study / "evidence/verification.json").read_text())
    assert author["pass"]
    assert all(sha(root / name) == digest for name, digest in author["source_hashes"].items())
author = json.loads((offtrace / "verification.json").read_text())
assert author["status"] == "pass"
assert all(sha(root / name) == digest for name, digest in author["hashes"].items())
freeze = json.loads((cw / "source-freeze.json").read_text())
assert all(sha(cw / name) == digest for name, digest in freeze["sha256"].items())
rewrite = {source.stem: "Poincare4D." + source.stem for source in local_sources}
rewrite.update({"PolarModelCoordinates": "Poincare4D.PolarModelCoordinates",
                "InteriorHalfLineGluing": "Poincare4D.AttachmentInteriorGluing",
                "RestrictedAdjunctionCoordinates": "Poincare4D.RestrictedAdjunctionCoordinates",
                "ActualEdgeNeighborhood": "Poincare4D.ActualEdgeNeighborhood",
                "EdgeHalfSpace": "Poincare4D.AttachmentEdgeHalfSpace",
                "CompactPlumbingManifold": "Poincare4D.CompactPlumbingManifold"})
records = []

def body(code):
    return "".join(line for line in code.splitlines(keepends=True) if not line.startswith("import "))

for source in local_sources:
    target = canonical / source.name
    old = source.read_text()
    new = re.sub(r"^import (\S+)$", lambda m: "import " + rewrite.get(m.group(1), m.group(1)), old, flags=re.M)
    assert body(old) == body(new)
    target.write_text(new)
    records.append({"research_source": str(source.relative_to(root)), "research_sha256": sha(source),
                    "canonical_source": str(target.relative_to(root)), "canonical_sha256": sha(target),
                    "proof_body_byte_identical": True})
for name, digest in freeze["sha256"].items():
    if not name.startswith("port/"):
        continue
    source = cw / name
    target = project / name.removeprefix("port/")
    assert not target.exists()
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(source, target)
    records.append({"research_source": str(source.relative_to(root)), "research_sha256": digest,
                    "canonical_source": str(target.relative_to(root)), "canonical_sha256": sha(target),
                    "source_byte_identical": True})
assert len(list((project / "PoincareLib").rglob("*.lean"))) == 41
provenance = project / "third_party/PoincareLib"
for source, target in [("source-freeze.json", "cw-source-freeze.json"),
                       ("initial-manifest.json", "cw-initial-manifest.json"),
                       ("official435-cw-port.patch", "official435-cw-port.patch"),
                       ("README.md", "cw-README.md")]:
    assert not (provenance / target).exists()
    shutil.copy2(cw / source, provenance / target)
aggregate = project / "Poincare4D.lean"
aggregate.write_text(aggregate.read_text() + "".join("import Poincare4D." + f.stem + "\n" for f in local_sources))
vendor_aggregate = project / "PoincareLib.lean"
vendor_aggregate.write_text(vendor_aggregate.read_text() +
    "import PoincareLib.Topology.CWComplex.Construction.CWRelativeHomotopy\n"
    "import PoincareLib.Topology.CWComplex.Construction.CWHomotopyPasting\n")
audit = gate / "AxiomAudit.lean"
text = audit.read_text()
oldqueries = re.findall(r"^#print axioms (\S+)$", text, re.M)
queryfiles = [interior / "evidence/AxiomAudit.lean", offtrace / "AxiomAudit.lean",
              atlas / "evidence/AxiomAudit.lean", cw / "evidence/AxiomAudit.lean"]
additions = []
for path in queryfiles:
    additions.extend(re.findall(r"^#print axioms (\S+)$", path.read_text(), re.M))
assert len(oldqueries) == 3372 and len(additions) == 119
assert len(set(oldqueries + additions)) == 3491
audit.write_text(text + "\n" + "".join("#print axioms " + name + "\n" for name in additions))
assert all(sha(project / name) == digest for name, digest in original.items())
report = {"scope": "Complete actual one-step H4 atlas and arbitrary CW-domain maps into exact benchmark punctures; original theorem incomplete",
          "local_module_count_before": 167, "local_module_count_after": 176,
          "vendored_reference_modules_before": 35, "vendored_reference_modules_after": 41,
          "new_public_queries": 119, "total_public_queries_requested": 3491,
          "prior_167_sources_unchanged": True, "prior_source_sha256": original,
          "new_source_mapping": records, "all_new_bodies_byte_identical": True,
          "review_evidence": ["research/" + name + "/verification.json" for name in reviews],
          "full_original_theorem_proved": False, "submitted": False}
(gate / "cw-one-step-atlas-integration.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({k: v for k, v in report.items() if k not in ["prior_source_sha256", "new_source_mapping"]}, indent=2))
