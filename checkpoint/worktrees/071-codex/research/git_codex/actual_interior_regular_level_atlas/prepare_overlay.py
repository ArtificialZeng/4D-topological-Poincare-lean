"""Link existing reference objects without modifying or rebuilding the references."""
from pathlib import Path
import json
p = Path(__file__).resolve().parent
spec = json.loads((p / "OVERLAY.json").read_text())
base = Path(spec["readonly_reference_root"])
dst = p / "overlay" / "DifferentialGeometry"
dst.mkdir(parents=True, exist_ok=True)
def materialize(rel):
    src, out = base / rel, dst / rel
    if out.is_symlink():
        out.unlink()  # Only this task-owned overlay link, never the reference.
    out.mkdir(exist_ok=True)
    for c in src.iterdir():
        d = out / c.name
        if not d.exists() and not d.is_symlink():
            d.symlink_to(c, target_is_directory=c.is_dir())
for rel in (Path("."), Path("Topology"), Path("Topology/Morse")):
    materialize(rel)
for item in spec["added_preexisting_objects"]:
    out, src = p / item["logical"], Path(item["actual"])
    assert src.is_file(), src
    if not out.exists() and not out.is_symlink():
        out.symlink_to(src)
(p / "objects").mkdir(exist_ok=True)
print("Read-only reference overlay prepared; no reference source/object changed.")
