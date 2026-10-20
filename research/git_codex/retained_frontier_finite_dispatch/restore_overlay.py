from pathlib import Path
import json

root = Path(__file__).resolve().parent
manifest = json.loads((root / "overlay_manifest.json").read_text())
cache = root / "dependency_objects"
count = 0
for relative, record in manifest["objects"].items():
    rel = Path(relative)
    if rel.is_absolute() or ".." in rel.parts or rel.suffix != ".olean":
        raise ValueError("Invalid local object path: " + relative)
    target = Path(record["target"])
    if not target.is_file():
        raise FileNotFoundError(target)
    link = cache / rel
    link.parent.mkdir(parents=True, exist_ok=True)
    if link.is_symlink():
        if link.resolve() != target.resolve():
            raise RuntimeError("Existing different object link: " + str(link))
    elif link.exists():
        raise RuntimeError("Refusing to overwrite existing object: " + str(link))
    else:
        link.symlink_to(target)
    count += 1
print("Existing object links preserved/restored:", count)
