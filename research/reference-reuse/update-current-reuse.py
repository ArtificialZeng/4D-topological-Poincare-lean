"""Record the actual local/reference import closure of the current entry module."""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parents[2]
study = Path(__file__).resolve().parent
project = root / "stable435/formal"
reference = root / "stable435/differential-geometry"
old = json.loads((study / "current-reuse.json").read_text())
local = set()
vendored = set()
upstream = set()
mathlib = set()
missing = set()
seen = set()

def visit(module):
    if module in seen:
        return
    seen.add(module)
    if module.startswith("Mathlib"):
        mathlib.add(module)
        return
    if module == "Poincare4D" or module.startswith("Poincare4D."):
        base = project
        local.add(module)
    elif module == "PoincareLib" or module.startswith("PoincareLib."):
        base = project
        vendored.add(module)
    elif module.startswith("DifferentialGeometry."):
        base = reference
        upstream.add(module)
    else:
        return
    path = base / (module.replace(".", "/") + ".lean")
    if not path.exists():
        missing.add(module)
        return
    for line in re.findall(r"^\s*(?:public\s+)?import\s+([^\n]+)", path.read_text(), re.M):
        for dependency in line.split("--")[0].split():
            if re.fullmatch(r"[\w.]+", dependency):
                visit(dependency)

visit("Poincare4D")
missing_objects = [module for module in sorted(upstream) if not (
    reference / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")).is_file()]
missing_vendor_objects = [module for module in sorted(vendored) if not (
    project / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")).is_file()]
old.update({"formal_modules": len(local - {"Poincare4D"}),
            "reference_modules_in_import_closure": len(upstream),
            "reference_modules": sorted(upstream),
            "vendored_poincarelib_modules_in_import_closure": len(vendored),
            "vendored_poincarelib_modules": sorted(vendored),
            "vendored_poincarelib_snapshot": "62db01af9388dc1d9b56b66d6674f4c09b2318a2",
            "required_reference_oleans_missing": missing_objects,
            "required_vendored_oleans_missing": missing_vendor_objects,
            "missing_source_imports": sorted(missing), "mathlib_roots": sorted(mathlib),
            "highdim_endpoint_in_our_import_closure": "DifferentialGeometry.Topology.HighDimensional.PoincareHighDim" in upstream,
            "three_dimensional_endpoint_in_our_import_closure": "DifferentialGeometry.Topology.ThreeManifold.Poincare" in upstream,
            "whole_frenzymath_repository_certified": False})
new_call = {"module": "Poincare4D.GeneralPunctureHomotopy",
            "reference": "Poincare.Topology.homotopyGroupSingularHomologyMap_injective",
            "result": "Every positive homotopy group of every exact benchmark puncture is trivial"}
if new_call not in old["representative_actual_calls"]:
    old["representative_actual_calls"].append(new_call)
(study / "current-reuse.json").write_text(json.dumps(old, indent=2) + "\n")
print(json.dumps({key: old[key] for key in ("formal_modules", "reference_modules_in_import_closure",
      "vendored_poincarelib_modules_in_import_closure", "required_reference_oleans_missing",
      "required_vendored_oleans_missing", "missing_source_imports")}, indent=2))
assert not missing and not missing_objects and not missing_vendor_objects
