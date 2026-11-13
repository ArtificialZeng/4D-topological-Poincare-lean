#!/usr/bin/env python3
"""Hash all regular artifacts and the exact link text of all created symlinks.

The manifest includes HANDOFF.md and the pre-existing preparation templates too.
It excludes itself (no self-referential digest) and does not follow external links.
Existing dependency object content hashes are separately in reachable_resolution.json.
"""
import hashlib
import json
import os
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / 'MANIFEST.sha256.json'


def entries():
    result = []
    for directory, dirs, files in os.walk(ROOT, followlinks=False):
        for name in files + [d for d in dirs if (Path(directory) / d).is_symlink()]:
            file = Path(directory) / name
            if file == MANIFEST:
                continue
            row = {'path': str(file.relative_to(ROOT))}
            if file.is_symlink():
                target = os.readlink(file)
                row.update(kind='symlink', target=target,
                           sha256_link_text=hashlib.sha256(os.fsencode(target)).hexdigest())
            else:
                row.update(kind='regular', size=file.stat().st_size,
                           sha256=hashlib.sha256(file.read_bytes()).hexdigest())
            result.append(row)
    return sorted(result, key=lambda r: r['path'])


if __name__ == '__main__':
    actual = entries()
    if '--verify' in sys.argv:
        expected = json.loads(MANIFEST.read_text())['entries']
        if expected != actual:
            raise SystemExit('Manifest verification FAILED')
        print('Manifest verification PASS:', len(actual), 'artifacts')
    else:
        MANIFEST.write_text(json.dumps({
            'root': str(ROOT),
            'self_excluded': 'MANIFEST.sha256.json',
            'symlink_hash_definition': 'SHA256 of os.fsencode(os.readlink(path)), no newline; external file not followed',
            'entries': actual}, indent=2) + '\n')
        print('Manifest written:', len(actual), 'artifacts')
