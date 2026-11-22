#!/usr/bin/env python3
"""Bind the exact imported object graph resolved by the bootstrap import probe."""
import gzip
import hashlib
import json
from pathlib import Path


root = Path(__file__).resolve().parents[1]
config = json.loads((root / 'environment/environment.json').read_bytes())
imports_file = root / 'dev/probe/objs/imports.json'
imports_data = imports_file.read_bytes()
resolution = config['import_resolution']
archived = gzip.decompress((root / 'environment' / resolution['archive']).read_bytes())
if imports_data != archived or hashlib.sha256(imports_data).hexdigest() != resolution['sha256']:
    raise SystemExit('Bootstrap resolution differs from the pinned module graph')
imports = json.loads(imports_data)
if len(imports) != resolution['module_count']:
    raise SystemExit('Unexpected module graph size')
by_name = {name: Path(path) for name, path in imports}
if len(by_name) != len(imports):
    raise SystemExit('Duplicate module names in the probed graph')
for name, binding in config['supplier_bindings'].items():
    if by_name[name] != Path(binding.get('resolved_search_entry', binding['olean']['path'])) or \
            by_name[name].resolve() != Path(binding['olean']['path']):
        raise SystemExit(f'Wrong resolved object for {name}')
    for kind in ('source', 'source_snapshot', 'olean', 'log', 'environment'):
        record = binding[kind]
        if hashlib.sha256(Path(record['path']).read_bytes()).hexdigest() != record['sha256']:
            raise SystemExit(f'Changed receipt-bound {kind} for {name}')
    if hashlib.sha256(Path(binding['receipt']).read_bytes()).hexdigest() != binding['receipt_sha256']:
        raise SystemExit(f'Changed supplier receipt for {name}')

for name, binding in config['canonical_libraries'].items():
    if by_name[name] != Path(binding['resolved_search_entry']):
        raise SystemExit(f'Wrong resolved canonical library entry for {name}')
    if by_name[name].resolve() != Path(binding['olean']['path']):
        raise SystemExit(f'Wrong resolved canonical object for {name}')
    for kind in ('source', 'olean'):
        record = binding[kind]
        if hashlib.sha256(Path(record['path']).read_bytes()).hexdigest() != record['sha256']:
            raise SystemExit(f'Changed pinned {kind} for {name}')

lean_lib = Path(config['lean']).parents[1] / 'lib/lean'
objects = root / 'objects/imports'
links = 0
for name, source in by_name.items():
    if source.is_relative_to(lean_lib):
        continue
    module = Path(*name.split('.')).with_suffix('.olean')
    # Lean chooses one namespace root. Keep each new wrapper and its prebuilt
    # DifferentialGeometry imports under the same root, for probes and builds.
    if name.startswith('DifferentialGeometry.'):
        targets = [root / 'objects' / module, root / 'dev/probe/objs' / module]
    else:
        targets = [objects / module]
    for target in targets:
        target.parent.mkdir(parents=True, exist_ok=True)
        for src, dst in [
            (source, target),
            (Path(f'{source}.private'), Path(f'{target}.private')),
            (Path(f'{source}.server'), Path(f'{target}.server')),
            (source.with_suffix('.ir'), target.with_suffix('.ir')),
            (source.with_suffix('.ir.sig'), target.with_suffix('.ir.sig')),
        ]:
            if src.is_file():
                if dst.is_symlink() and dst.readlink() == src:
                    continue
                dst.symlink_to(src)
                links += 1
print(f'Bound {len(by_name)} imported modules including the pinned toolchain, {links} new links.')
