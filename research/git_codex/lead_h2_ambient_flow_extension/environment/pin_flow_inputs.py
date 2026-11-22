#!/usr/bin/env python3
"""Archive the expanded import graph and bind each newly selected flow dependency."""
import gzip
import hashlib
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
prior = root.parent / 'lead_h2_radial_ambient_velocity'
config_file = root / 'environment/environment.json'
config = json.loads(config_file.read_bytes())
dg = Path(config['differential_geometry_checkout'])
commit = config['differential_geometry_commit']
sha = lambda data: hashlib.sha256(data).hexdigest()
record = lambda p: {'path': str(p.resolve()), 'sha256': sha(p.read_bytes())}
git_at = lambda repo, ref, rel: subprocess.check_output(
    ['git', '-C', str(repo), 'show', f'{ref}:{rel}']
)

old = dict(json.loads(gzip.decompress((prior / 'environment/import-resolution.json.gz').read_bytes())))
data = (root / 'dev/probe/objs/imports.json').read_bytes()
imports = dict(json.loads(data))
assert all(imports.get(name) == path for name, path in old.items())
assert not (imports.keys() & config['vendor_wrappers'].keys())
archive = root / 'environment/import-resolution.json.gz'
archive.write_bytes(gzip.compress(data, mtime=0))
config['import_resolution'] = dict(module_count=len(imports), sha256=sha(data), archive=archive.name)

reference = Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_tube_parallel_ambient_isotopy')
receipt_env = record(reference / 'environment.json')
reference_order = json.loads((reference / 'reference_build_plan.json').read_bytes())
config['legacy_flow_receipts'] = {}
mathlib = dg.parent / 'formal/.lake/packages/mathlib'
mathlib_commit = subprocess.check_output(['git', '-C', str(mathlib), 'rev-parse', 'HEAD'], text=True).strip()
for name in reference_order + [
    'DifferentialGeometry.Analysis.ODE.TimeDependentFlow.DiffeomorphismFamily.ManifoldIntegralFlow',
    'Mathlib.Geometry.Manifold.Algebra.LieGroup',
]:
    rel = Path(*name.split('.')).with_suffix('.lean')
    repo, revision = (mathlib, mathlib_commit) if name.startswith('Mathlib.') else (dg, commit)
    source = repo / rel
    entry = Path(imports[name])
    assert source.read_bytes() == git_at(repo, revision, rel)
    config['canonical_libraries'][name] = dict(
        source=record(source), olean=record(entry), resolved_search_entry=str(entry),
        source_commit=revision,
    )
    if name in reference_order:
        valid = []
        for receipt in sorted((reference / 'build').glob(f'Reference-{rel.stem}-*.json')):
            payload = json.loads(receipt.read_bytes())
            if payload['exit_code'] == 0 and payload['module'] == name:
                compiled = Path(payload['command'][-1])
                if compiled.read_bytes() == entry.read_bytes():
                    valid.append((receipt, payload))
        assert valid, name
        receipt, payload = valid[-1]
        assert payload['command'][0] == config['lean']
        assert payload['source_sha256'] == sha(source.read_bytes())
        assert Path(payload['source']).resolve() == source.resolve()
        config['legacy_flow_receipts'][name] = {
            'receipt': record(receipt), 'log': record(receipt.with_suffix('.txt')),
            'environment': receipt_env,
            'receipt_output_olean': record(Path(payload['command'][-1])),
            'resolved_target_same_path': Path(payload['command'][-1]).resolve() == entry.resolve(),
        }
config_file.write_text(json.dumps(config, indent=2) + '\n')
print('Pinned original import entries:', len(old), 'new entries:', len(imports) - len(old))
print('Pinned receipt/source/object ancestry:', len(config['legacy_flow_receipts']), 'flow dependencies')
