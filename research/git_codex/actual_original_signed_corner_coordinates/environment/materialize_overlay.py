#!/usr/bin/env python3
"""Restore only the recorded local cached-module links. Never overwrite files."""
import json
from pathlib import Path
root = Path(__file__).resolve().parent.parent
manifest = json.loads((root/'environment/overlay-map.json').read_text())
count = 0
for supplier in manifest['suppliers']:
    base = Path(supplier['root'])
    for name in supplier['paths']:
        rel = Path(name)
        if rel.is_absolute() or '..' in rel.parts or rel.parts[0] != 'DifferentialGeometry':
            raise SystemExit('Invalid recorded relative path')
        source, target = base/rel, root/'supplier_overlay'/rel
        if not source.is_file():
            raise SystemExit('Missing existing supplier cache: '+str(source))
        if target.exists() or target.is_symlink():
            if not target.is_symlink() or target.resolve() != source.resolve():
                raise SystemExit('Refusing to overwrite: '+str(target))
        else:
            target.parent.mkdir(parents=True,exist_ok=True)
            target.symlink_to(source)
        count += 1
print(f'Confirmed {count} exact cached-module links; no mathematical source modified.')
