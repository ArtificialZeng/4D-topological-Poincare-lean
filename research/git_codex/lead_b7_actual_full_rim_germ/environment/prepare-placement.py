#!/usr/bin/env python3
"""Bind the separately integrated original placement objects to the existing author union."""
import hashlib
import json
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parents[1]
base_config = root / 'environment/environment.json'
base_manifest = root / 'environment/ORIGINAL-BINDINGS.json'
upstream = Path('/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_b7_theorem42_actual_topological_placement')
upstream_config = upstream / 'environment/environment.json'
integration = '68a2a7787e'
config = json.loads(base_config.read_text())
manifest = json.loads(base_manifest.read_text())
author = json.loads(upstream_config.read_text())
base_paths = [Path(name) for name in config['LEAN_PATH'].split(':')]
author_paths = [Path(name) for name in author['LEAN_PATH'].split(':')]
lean_lib = Path(config['lean']).parents[1] / 'lib/lean'
overlay = root / 'objects/placement-imports'
overlay.mkdir(exist_ok=True)
seen = set()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def bind(module):
    if module in seen:
        return
    seen.add(module)
    relative = Path(*module.split('.')).with_suffix('.olean')
    if any((p / relative).is_file() for p in [*base_paths, lean_lib]):
        return
    object_file = next((p / relative for p in author_paths if (p / relative).is_file()), None)
    if object_file is None:
        raise SystemExit('Missing placement dependency ' + module)
    supplier = object_file.parent.parent
    source = supplier / 'source' / (module + '.lean')
    if not source.is_file():
        raise SystemExit('Missing source for ' + str(object_file))
    source_hash = digest(source)
    object_hash = digest(object_file)
    receipt = None
    for candidate in sorted((supplier / 'build').glob(module + '-*.json')):
        data = json.loads(candidate.read_text())
        if (data['exit_code'], data['source_sha256'], data['olean_sha256']) == (0, source_hash, object_hash):
            receipt = candidate
            assert digest(Path(data['source_snapshot'])) == source_hash
            break
    if receipt is None:
        raise SystemExit('No official binding for ' + module)
    relative_source = Path(*source.parts[source.parts.index('research'):])
    committed = subprocess.check_output(['git','show',f'{integration}:{relative_source}'],cwd=root)
    if hashlib.sha256(committed).hexdigest() != source_hash:
        raise SystemExit('Placement source differs from integration ' + module)
    target = overlay / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    for src, dst in [
        (object_file, target),
        (Path(f'{object_file}.private'), Path(f'{target}.private')),
        (Path(f'{object_file}.server'), Path(f'{target}.server')),
        (object_file.with_suffix('.ir'), target.with_suffix('.ir')),
        (object_file.with_suffix('.ir.sig'), target.with_suffix('.ir.sig')),
    ]:
        if src.is_file():
            if dst.is_symlink() and dst.readlink() == src:
                continue
            dst.symlink_to(src)
    manifest['bindings'].append(dict(module=module, source=str(source), olean=str(target), receipt=str(receipt),
        source_sha256=source_hash, olean_sha256=object_hash, receipt_sha256=digest(receipt)))
    for imported in re.findall(r'(?m)^(?:(?:public|private) )?import ([\w.]+)\s*$', source.read_text()):
        bind(imported)


bind('B7Theorem42ActualPlacement')
config['LEAN_PATH'] += ':' + str(overlay)
for path in (base_config, base_manifest, upstream_config):
    manifest['author_environments'].append(dict(path=str(path), sha256=digest(path)))
(root / 'environment/placement-environment.json').write_text(json.dumps(config, indent=2) + '\n')
(root / 'environment/PLACEMENT-BINDINGS.json').write_text(json.dumps(manifest, indent=2) + '\n')
print('Placement import closure added:', ', '.join(
    d['module'] for d in manifest['bindings'] if str(overlay) in d['olean']))
