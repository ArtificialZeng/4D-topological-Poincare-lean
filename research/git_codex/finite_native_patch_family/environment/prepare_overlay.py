#!/usr/bin/env python3
"""Populate only this scope's private object overlay with read-only links.
Never overwrites an existing object, source, directory, or link.
"""
from pathlib import Path
import json

root = Path(__file__).resolve().parent.parent
config = json.loads((root / 'environment/environment.json').read_text())
reference = next(
    Path(item) / 'DifferentialGeometry'
    for item in config['LEAN_PATH'].split(':')
    if item.endswith('/stable435/differential-geometry/.lake/build/lib/lean')
)
private = root / 'objects/DifferentialGeometry'
private.mkdir(parents=True, exist_ok=True)

def merge(source, target):
    for child in source.iterdir():
        destination = target / child.name
        if not destination.exists() and not destination.is_symlink():
            destination.symlink_to(child, target_is_directory=child.is_dir())
        elif child.is_dir() and destination.is_dir() and not destination.is_symlink():
            merge(child, destination)

merge(reference, private)
print('Private read-only reference links ready; all existing private objects preserved.')
