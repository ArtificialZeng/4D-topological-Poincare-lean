"""Unify already-built DifferentialGeometry module paths, without rebuilding producers.

Lean resolves a top-level namespace from its first LEAN_PATH provider. Preserve
provider order while linking each unchanged module's existing artifact bundle.
No source or producer directory is written.
"""
from pathlib import Path
import json

scope = Path(__file__).resolve().parent
config = json.loads((scope / 'environment.json').read_text())
compat = scope / 'compatibility'
namespace = compat / 'DifferentialGeometry'
if namespace.is_symlink():
    namespace.unlink()  # own former directory link only; never follow into a producer
namespace.mkdir(parents=True, exist_ok=True)
selected = {}
for entry in config['LEAN_PATH'].split(':'):
    provider = Path(entry)
    if provider == compat:
        continue
    source = provider / 'DifferentialGeometry'
    if not source.is_dir():
        continue
    for obj in source.rglob('*.olean'):
        rel = obj.relative_to(source)
        if rel in selected:
            continue
        selected[rel] = obj
        base = obj.name[:-len('.olean')]
        for artifact in obj.parent.glob(base + '.*'):
            if not artifact.is_file():
                continue
            out = namespace / artifact.relative_to(source)
            out.parent.mkdir(parents=True, exist_ok=True)
            if not out.exists() and not out.is_symlink():
                out.symlink_to(artifact)
print(f'Linked {len(selected)} existing DifferentialGeometry modules; no rebuild.')
(compat / 'compatibility-providers.json').write_text(json.dumps(
    {str(k):str(v) for k,v in sorted(selected.items())}, indent=2) + '\n')
