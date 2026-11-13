#!/usr/bin/env python3
"""Regenerate the complete local package overlay with the rebuilt HornSpatial API."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
UNION = ROOT / 'union'
REPAIRED = ROOT / 'repaired_union'
MODULE = Path('Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension')
OBJECTS = ROOT / 'objects/integrity'


def link(destination, source):
    destination.relative_to(REPAIRED)
    if destination.is_symlink():
        if destination.readlink() == source:
            return
        destination.unlink()
    elif destination.exists():
        raise RuntimeError('Unexpected existing file ' + str(destination))
    destination.symlink_to(source)


def overlay(relative=Path()):
    destination = REPAIRED / relative
    destination.mkdir(parents=True, exist_ok=True)
    for source in (UNION / relative).iterdir():
        child = relative / source.name
        target = destination / source.name
        if child in MODULE.parents and child != Path():
            overlay(child)
        elif child.parent == MODULE.parent and child.name.startswith(MODULE.name + '.'):
            rebuilt = OBJECTS / child
            if rebuilt.is_file():
                link(target, rebuilt)
        else:
            link(target, source)


def main():
    rebuilt = OBJECTS / MODULE.with_suffix('.olean')
    if not rebuilt.is_file():
        raise RuntimeError('Build the committed HornRepresentativeExtension source first')
    if not (UNION / 'IdealTheorem81.olean').is_file():
        raise RuntimeError('Regenerate the accepted union with setup_unified.py first')
    overlay()
    config = json.loads((ROOT / 'environment/unified.json').read_text())
    config.update(LEAN_PATH=str(REPAIRED),
                  purpose='LEAD-CX-UNIFY-ENV follow-up 1, HornSpatial committed public API restored',
                  objects=str(OBJECTS), source_dir=str(ROOT / 'source/integrity'),
                  no_dependency_rebuild=False,
                  repaired_from=str(ROOT / 'environment/unified.json'),
                  rebuilt_modules=['.'.join(MODULE.parts)])
    (ROOT / 'environment/repaired.json').write_text(json.dumps(config, indent=2) + '\n')
    print('Repaired environment written. Rebuilt object SHA256',
          hashlib.sha256(rebuilt.read_bytes()).hexdigest())


if __name__ == '__main__':
    main()
