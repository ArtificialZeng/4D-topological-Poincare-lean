#!/usr/bin/env python3
"""Verify actual official builds, frozen targets, all-owned audit and provenance."""
import collections
import datetime
import hashlib
import json
import pathlib
import re

root = pathlib.Path(__file__).resolve().parent.parent
hashof = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
modules = ['SmoothSignedBoundaryTarget', 'LiftedSheetNetwork', 'LiftedOriginalPairs',
           'SmoothSignedBoundaries', 'RawSmoothSignedBoundaryConsumer', 'AuditSmoothSignedBoundary',
           'ActualCornerVelocities', 'TransverseSignedBoundaries',
           'RawTransverseSignedBoundaryConsumer', 'AuditSmoothSignedWhitneyBoundaries']
gate_modules = {'AuditSmoothSignedBoundary', 'AuditSmoothSignedWhitneyBoundaries'}
attempts = []
finals = []
for module in modules:
    files = sorted((root / 'build').glob(module + '-*.json'))
    assert files, module
    for file in files:
        r = json.loads(file.read_text())
        for pkey, hkey in [('source_snapshot', 'source_snapshot_sha256'),
                           ('log_path', 'log_sha256'),
                           ('environment_snapshot', 'environment_sha256')]:
            assert hashof(pathlib.Path(r[pkey])) == r[hkey], (file, pkey)
        assert r['source_sha256'] == r['source_snapshot_sha256'], file
        attempts.append({'receipt': str(file), 'receipt_sha256': hashof(file),
                         'exit_code': r['exit_code'], 'watchdog_reason': r['watchdog_reason']})
    file = files[-1]
    r = json.loads(file.read_text())
    assert r['exit_code'] == 0 and r['watchdog_reason'] is None, file
    assert r['source_sha256'] == r['source_sha256_after'] == hashof(
        root / 'source' / (module + '.lean')), file
    assert r['environment_sha256'] == r['environment_sha256_after'], file
    assert r['wrapper_sha256'] == hashof(root / 'environment/build.py'), file
    assert r['olean_sha256'] == hashof(pathlib.Path(r['olean_path'])), file
    finals.append({'module': module, 'receipt': str(file), 'receipt_sha256': hashof(file),
                   'source_sha256': r['source_sha256'], 'olean_sha256': r['olean_sha256'],
                   'environment_sha256': r['environment_sha256'],
                   'peak_rss_bytes': r['peak_rss_bytes']})
assert set(p.stem for p in (root / 'source').glob('*.lean')) == set(modules)
assert finals[-1]['environment_sha256'] == hashof(root / 'environment/environment.json')
freeze = json.loads((root / 'environment/target-freeze-002.json').read_text())
assert freeze['sha256'] == finals[0]['source_sha256']
target_receipt = json.loads(pathlib.Path(finals[0]['receipt']).read_text())
first_proof = json.loads((root / 'build/LiftedSheetNetwork-001.json').read_text())
assert target_receipt['finished_at'] < first_proof['started_at']

for file in [root / 'CP1.json', root / 'CP2.json']:
    cp = json.loads(file.read_text())
    for rec in cp['records'].values():
        assert hashof(pathlib.Path(rec['receipt'])) == rec['receipt_sha256']
        r = json.loads(pathlib.Path(rec['receipt']).read_text())
        assert rec['source_sha256'] == r['source_sha256'] and r['exit_code'] == 0

for rec in json.loads((root / 'environment/reference-inputs.json').read_text()):
    if 'module' in rec:
        for pkey, hkey in [('receipt', 'receipt_sha256'), ('source', 'source_sha256'),
                           ('olean', 'olean_sha256')]:
            assert hashof(pathlib.Path(rec[pkey])) == rec[hkey], (rec['module'], pkey)
    else:
        assert hashof(pathlib.Path(rec['path'])) == rec['sha256']

gate = json.loads(pathlib.Path(finals[-1]['receipt']).read_text())
log = pathlib.Path(gate['log_path']).read_text()
counts = collections.Counter()
names = set()
generated = private = 0
for line in log.splitlines():
    if not line.startswith('AUDIT\t'):
        continue
    _, module, name, is_private, is_generated, axioms = line.split('\t')
    assert name not in names and module in modules
    names.add(name)
    counts[module] += 1
    generated += is_generated == 'true'
    private += is_private == 'true'
    assert set(re.findall(r'[A-Za-z_][A-Za-z_0-9.]*', axioms)) <= {
        'propext', 'Classical.choice', 'Quot.sound'}, (name, axioms)
assert set(counts) == set(modules) - gate_modules, counts
for module, count in counts.items():
    assert f'\nMODULE\t{module}\t{count}\n' in log
assert f'\nCOUNT\t{len(names)}\n' in log
assert '\nGATE_CURRENT\tAuditSmoothSignedWhitneyBoundaries\t0\n' in log
assert '\nGATE_IMPORTED\tAuditSmoothSignedBoundary\t0\n' in log
assert '\nSTD3\t#[propext, Classical.choice, Quot.sound]\n' in log

tool = json.loads((root / 'environment/toolchain.json').read_text())
cfg = json.loads((root / 'environment/environment.json').read_text())
assert tool['exit_code'] == 0 and '4.35.0,' in tool['stdout'] and 'Release' in tool['stdout']
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in tool['stdout']
assert tool['lean_sha256'] == hashof(pathlib.Path(cfg['lean']))

previous = json.loads((root / 'environment/predecessor-preservation.json').read_text())
previous_manifest = pathlib.Path(previous['manifest'])
assert hashof(previous_manifest) == previous['manifest_sha256']
for rel, h in json.loads(previous_manifest.read_text()).items():
    assert hashof(pathlib.Path(previous['scope']) / rel) == h, rel

result = dict(status='AUTHOR_VERIFIED_SMOOTH_SIGNED_BOUNDARIES_AND_TRANSVERSE_CORNERS',
    verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    final_receipts=finals, all_attempts=attempts,
    audited_declarations=len(names), module_counts=dict(counts),
    private_declarations=private, generated_declarations=generated,
    allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
    unsafe_partial_implementedBy_owned_axioms=False,
    frozen_target_unchanged_since_source_interface_repair=True,
    checkpoint_counts=[58, len(names)],
    signed_final='Poincare4D.SmoothSignedWhitneyBoundaries.smoothSignedBoundaryTarget_holds',
    corner_final='Poincare4D.SmoothSignedWhitneyBoundaries.transverseSmoothSignedBoundaryTarget_holds',
    raw_consumers=['Poincare4D.SmoothSignedWhitneyBoundaries.actualSmoothSignedBoundaryConsumer',
                   'Poincare4D.SmoothSignedWhitneyBoundaries.actualTransverseSmoothSignedBoundaryConsumer'],
    same_selected_smooth_arcs_and_disks=True,
    exact_disk_boundary=True,
    actual_corner_tangent_fiber='Original positive intersection at 0, original matched intersection at 1, both velocities equality-transported to that very point.',
    temporary_core_inputs_remaining=[],
    raw_geometric_inputs=['Original smooth injective immersions',
        'fixed original sheet whiskers', 'supplied plus/minus one signs',
        'zero actual labelled group-ring sum',
        'for CP2, actual tangent-range complementarity at all original meetings'],
    ds100_source_interface='DS100 curve theorem is for distinct norm-sphere CellBoundary3. This packet keeps actual metric SphereTwo, reuses DS100 equality-certified fiber transport and Mathlib pair_iff′ criterion.',
    previous_scope_manifest_unchanged=True,
    optional_cp3_completed=False,
    remaining_scope=['geometric orientation sign convention and its actual vanishing producer',
        'optional working-component specialization without inventing a component manifold instance',
        'corner rounding of the whole closed circle', 'smooth immersed/framed/embedded Whitney disks',
        'framing extension and disk disjointness', 'DET/Whitney moves/geometric cancellation',
        'same-W product and original Poincare theorem'],
    verification_script_sha256=hashof(pathlib.Path(__file__)))
(root / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
manifest = {}
for folder in ['source', 'build', 'environment', 'objects']:
    for p in sorted((root / folder).rglob('*')):
        if p.is_file():
            manifest[str(p.relative_to(root))] = hashof(p)
for name in ['CP1.json', 'CP2.json', 'verification.json', 'REPORT.md', 'HANDOFF.md']:
    p = root / name
    assert p.exists(), name
    manifest[name] = hashof(p)
(root / 'MANIFEST.json').write_text(json.dumps(manifest, indent=2) + '\n')
(root / 'MANIFEST.sha256').write_text(hashof(root / 'MANIFEST.json') + '  MANIFEST.json\n')
print(json.dumps({k: result[k] for k in ['status', 'audited_declarations', 'module_counts',
    'private_declarations', 'generated_declarations', 'temporary_core_inputs_remaining']}, indent=2))
