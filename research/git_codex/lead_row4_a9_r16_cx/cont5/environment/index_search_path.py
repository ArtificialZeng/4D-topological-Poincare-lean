"""Index the existing first-owner olean paths without changing any import object."""
import json
import os
from pathlib import Path
import subprocess

scope = Path(__file__).resolve().parent.parent
environment = scope / "environment" / "environment.json"
original = environment.with_name("environment-original.json")
if not original.exists():
    original.write_bytes(environment.read_bytes())
config = json.loads(original.read_text())
search = [Path(path) for path in config["LEAN_PATH"].split(":") if path]
owner = {}
entries = {}
for root in search[1:]:
    try:
        children = list(os.scandir(root))
    except FileNotFoundError:
        continue
    names = {e.name for e in children}
    entries[root] = names
    for child in children:
        if child.is_dir():
            owner.setdefault(child.name, root)
        elif child.name.endswith(".olean"):
            owner.setdefault(child.name.removesuffix(".olean"), root)

index = scope / "environment" / "import-index"
index.mkdir(exist_ok=True)
links = {}
for name, root in owner.items():
    for suffix in ("", ".olean", ".olean.private", ".olean.server", ".ilean", ".ir"):
        basename = name + suffix
        if basename not in entries[root]:
            continue
        source = root / basename
        destination = index / basename
        if not os.path.lexists(destination):
            destination.symlink_to(source, target_is_directory=source.is_dir())
        if destination.resolve(strict=True) != source.resolve(strict=True):
            raise ValueError(f"Import index alias mismatch: {destination} -> {source}")
        links[basename] = str(source)

(index.parent / "import-index-bindings.json").write_text(json.dumps(links, indent=2) + "\n")
maintainer = Path("/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/tools/mkscope_from.py")
subprocess.run(
    ["python3", str(maintainer), str(scope), config["purpose"], str(original), str(index)],
    check=True,
)
print(f"Indexed {len(owner)} first-owner import roots with {len(links)} symlinks.")
