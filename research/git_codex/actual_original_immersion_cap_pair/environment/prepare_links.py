"""Recreate this scope's recorded module aliases; never overwrite real files.
Run with --check after restoring dependencies to verify all target hashes.
"""
from pathlib import Path
import json, hashlib, sys

S=Path(__file__).resolve().parent.parent
rows=json.loads((S/'environment/symlink-manifest.json').read_text())
for row in rows:
    p=S/row['path']
    assert p.is_relative_to(S)
    if '--check' in sys.argv:
        assert p.is_symlink() and p.resolve()==Path(row['target']),p
        assert hashlib.sha256(p.read_bytes()).hexdigest()==row['sha256'],p
    else:
        p.parent.mkdir(parents=True,exist_ok=True)
        if p.is_symlink():
            assert p.resolve()==Path(row['target']),p
        elif p.exists():
            raise SystemExit('Preserving conflicting real file: '+str(p))
        else:p.symlink_to(row['target'])
print('CHECKED' if '--check' in sys.argv else 'PREPARED',len(rows),'recorded links')
