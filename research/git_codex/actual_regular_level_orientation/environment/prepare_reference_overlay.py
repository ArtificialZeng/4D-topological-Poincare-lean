#!/usr/bin/env python3
"""Recreate only read-only links to inherited DG objects; keep locally built objects.
No dependency source or inherited object is edited. Compiler outputs stay in this scope.
"""
import json,pathlib
root=pathlib.Path(__file__).resolve().parent.parent
config=json.loads((root/'environment/environment.json').read_text())
out=root/'objects/DifferentialGeometry'
created=0
for prefix in config['LEAN_PATH'].split(':')[1:]:
    bank=pathlib.Path(prefix)/'DifferentialGeometry'
    if not bank.is_dir():continue
    for source in bank.rglob('*'):
        if not source.is_file():continue
        target=out/source.relative_to(bank)
        if target.exists():continue
        target.parent.mkdir(parents=True,exist_ok=True)
        target.symlink_to(source)
        created+=1
print('Inherited read-only DG object links created:',created)
