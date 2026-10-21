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
modules = ['SmoothSphereArcsTarget', 'SmoothLocalPointPush', 'SmoothFiniteObstaclePush',
           'SmoothPointPushConsumer', 'AuditSmoothPointPush', 'SmoothFiniteTransitivity',
           'SmoothSphereChart', 'SmoothPlanarNetwork', 'SmoothSphereNetwork',
           'SmoothSphereNetworkConsumer', 'AuditSmoothSphereNetwork', 'SmoothSheetsTarget',
           'SmoothSheetNetworks', 'SmoothOriginalSheetPairs', 'SmoothMatchedSheets',
           'SmoothMatchedSheetsConsumer', 'AuditSmoothDisjointSphereArcs']
gate_modules = {'AuditSmoothPointPush', 'AuditSmoothSphereNetwork', 'AuditSmoothDisjointSphereArcs'}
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
freeze = json.loads((root / 'environment/target-freeze.json').read_text())
assert freeze['sha256'] == finals[0]['source_sha256']
target_receipt = json.loads(pathlib.Path(finals[0]['receipt']).read_text())
first_proof = json.loads((root / 'build/SmoothLocalPointPush-001.json').read_text())
assert target_receipt['finished_at'] < first_proof['started_at']

freeze_sheet = json.loads((root / 'environment/sheets-target-freeze.json').read_text())
assert freeze_sheet['sha256'] == hashof(root / 'source/SmoothSheetsTarget.lean')
sheet_target_receipt = json.loads((root / 'build/SmoothSheetsTarget-001.json').read_text())
sheet_first_proof = json.loads((root / 'build/SmoothSheetNetworks-001.json').read_text())
assert sheet_target_receipt['finished_at'] < sheet_first_proof['started_at']

for file in [root / 'CP1.json', root / 'CP2.json', root / 'CP3.json']:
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
assert '\nGATE_CURRENT\tAuditSmoothDisjointSphereArcs\t0\n' in log
assert '\nGATE_IMPORTED\tAuditSmoothSphereNetwork\t0\n' in log
assert '\nGATE_IMPORTED\tAuditSmoothPointPush\t0\n' in log
assert '\nSTD3\t#[propext, Classical.choice, Quot.sound]\n' in log

tool = json.loads((root / 'environment/toolchain.json').read_text())
cfg = json.loads((root / 'environment/environment.json').read_text())
assert tool['exit_code'] == 0 and '4.35.0,' in tool['stdout'] and 'Release' in tool['stdout']
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in tool['stdout']
assert tool['lean_sha256'] == hashof(pathlib.Path(cfg['lean']))

result = dict(status='AUTHOR_VERIFIED_SMOOTH_POINT_PUSH_REGULAR_SPHERE_AND_ORIGINAL_SHEET_ARCS',
    verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    final_receipts=finals, all_attempts=attempts,
    audited_declarations=len(names), module_counts=dict(counts),
    private_declarations=private, generated_declarations=generated,
    allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
    unsafe_partial_implementedBy_owned_axioms=False,
    frozen_targets_unchanged=True,
    checkpoint_counts=[9, 34, len(names)],
    point_push_final='Poincare4D.SmoothDisjointSphereArcs.smoothPointMoveTarget_holds',
    sphere_final='Poincare4D.SmoothDisjointSphereArcs.smoothSphereNetworkTarget_holds',
    sheet_final='Poincare4D.SmoothDisjointSphereArcs.smoothOriginalSheetsTarget_holds',
    raw_consumers=['Poincare4D.SmoothDisjointSphereArcs.actualSmoothPointPushConsumer',
                   'Poincare4D.SmoothDisjointSphereArcs.actualSmoothSphereNetworkConsumer',
                   'Poincare4D.SmoothDisjointSphereArcs.actualSmoothMatchedSheetsConsumer'],
    named_smooth_chart_bridge=['sphereChartInverse_smooth', 'sphereChartForward_smooth_at',
                               'sphereChartInverse_regular'],
    temporary_core_inputs_remaining=[],
    original_sheet_inputs='Original smooth injective immersions and a fixed-point-free involution on their actual finite common image.',
    remaining_scope=['signed/group-ring matching adapter if desired',
                     'compatible whiskers and nullhomotopies',
                     'rounding the two sheet-switching corners if required by a later smooth circle contract',
                     'smooth immersed/framed Whitney disks and disk disjointness',
                     'Whitney moves, DET/Casson handles and geometric cancellation',
                     'global normalization, same-W product and original Poincare theorem'],
    verification_script_sha256=hashof(pathlib.Path(__file__)))
(root / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
manifest = {}
for folder in ['source', 'build', 'environment', 'objects']:
    for p in sorted((root / folder).rglob('*')):
        if p.is_file():
            manifest[str(p.relative_to(root))] = hashof(p)
for name in ['CP1.json', 'CP2.json', 'CP3.json', 'verification.json', 'REPORT.md', 'HANDOFF.md']:
    p = root / name
    assert p.exists(), name
    manifest[name] = hashof(p)
(root / 'MANIFEST.json').write_text(json.dumps(manifest, indent=2) + '\n')
print(json.dumps({k: result[k] for k in ['status', 'audited_declarations', 'module_counts',
    'private_declarations', 'generated_declarations', 'temporary_core_inputs_remaining']}, indent=2))
