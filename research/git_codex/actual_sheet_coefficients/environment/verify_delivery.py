#!/usr/bin/env python3
"""Verify frozen contracts, source-bound official builds, std3/safety and preservation."""
import collections
import datetime
import hashlib
import json
import pathlib
import re

root = pathlib.Path(__file__).resolve().parent.parent
hashof = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
modules = [
    'ActualSheetCoefficientTarget', 'ActualCoefficientChangeTarget',
    'ComputedCoefficientBoundaryTarget', 'ActualSheetDerivatives',
    'ActualSheetCoefficients', 'RawActualSheetCoefficientConsumer',
    'AuditActualSheetCoefficients', 'ActualCoefficientChanges',
    'RawActualCoefficientChangeConsumer', 'AuditActualCoefficientChanges',
    'ComputedCoefficientBoundaries', 'RawComputedCoefficientBoundaryConsumer',
    'ActualSheetCoefficientConsumers', 'AuditActualSheetCoefficientFinal',
]
gates = {'AuditActualSheetCoefficients', 'AuditActualCoefficientChanges',
         'AuditActualSheetCoefficientFinal'}
assert {p.stem for p in (root / 'source').glob('*.lean')} == set(modules)
cfg = json.loads((root / 'environment/environment.json').read_text())
attempts, finals, final_data = [], [], {}
for module in modules:
    files = sorted((root / 'build').glob(module + '-*.json'))
    assert files, module
    for file in files:
        r = json.loads(file.read_text())
        for pk, hk in [('source_snapshot', 'source_snapshot_sha256'),
                       ('log_path', 'log_sha256'),
                       ('environment_snapshot', 'environment_sha256')]:
            assert hashof(pathlib.Path(r[pk])) == r[hk], (file, pk)
        assert r['source_sha256'] == r['source_snapshot_sha256'] == r['source_sha256_after']
        assert r['environment_sha256'] == r['environment_sha256_after']
        assert r['wrapper_sha256'] == hashof(root / 'environment/build.py')
        assert r['command'][0] == cfg['lean']
        assert '-DautoImplicit=false' in r['command']
        assert r['command'][-3:] == [str(root / 'source' / (module + '.lean')),
                                   '-o', str(root / 'objects' / (module + '.olean'))]
        attempts.append({'receipt': str(file), 'receipt_sha256': hashof(file),
                         'exit_code': r['exit_code'], 'watchdog_reason': r['watchdog_reason']})
    file = files[-1]
    r = json.loads(file.read_text())
    assert r['exit_code'] == 0 and r['watchdog_reason'] is None, file
    assert r['source_sha256'] == hashof(root / 'source' / (module + '.lean'))
    assert r['olean_sha256'] == hashof(pathlib.Path(r['olean_path']))
    assert r['environment_sha256'] == hashof(root / 'environment/environment.json')
    final_data[module] = r
    finals.append({'module': module, 'receipt': str(file), 'receipt_sha256': hashof(file),
                   'source_sha256': r['source_sha256'], 'olean_sha256': r['olean_sha256'],
                   'environment_sha256': r['environment_sha256'],
                   'peak_rss_bytes': r['peak_rss_bytes']})

# Dependency chronology and actual module resolution: no stale local producer.
search_path = [pathlib.Path(s) for s in cfg['LEAN_PATH'].split(':')]
def resolve(module):
    rel = pathlib.Path(*module.split('.')).with_suffix('.olean')
    return next(p / rel for p in search_path if (p / rel).is_file())
for module in modules:
    text = (root / 'source' / (module + '.lean')).read_text()
    assert resolve(module) == root / 'objects' / (module + '.olean')
    for dep in re.findall(r'^import ([A-Za-z0-9_.]+)\s*$', text, re.M):
        if dep in final_data:
            assert final_data[dep]['finished_at'] < final_data[module]['started_at'], (module, dep)

freeze_specs = [
    ('target-freeze.json', 'ActualSheetCoefficientTarget', 'ActualSheetDerivatives'),
    ('coordinate-change-target-freeze.json', 'ActualCoefficientChangeTarget', 'ActualCoefficientChanges'),
    ('boundary-target-freeze.json', 'ComputedCoefficientBoundaryTarget', 'ComputedCoefficientBoundaries'),
]
for filename, target, proof in freeze_specs:
    f = json.loads((root / 'environment' / filename).read_text())
    assert f['sha256'] == final_data[target]['source_sha256']
    assert f['at'] < final_data[target]['started_at']
    assert final_data[target]['finished_at'] < final_data[proof]['started_at']

# Each consumer spells the same raw forall type, rather than a renamed opaque goal.
for target, definition, consumer, theorem in [
    ('ActualSheetCoefficientTarget', 'actualOriginalSheetCoefficientTarget',
     'RawActualSheetCoefficientConsumer', 'actualOriginalSheetCoefficientConsumer'),
    ('ActualCoefficientChangeTarget', 'actualCoordinateChangeTarget',
     'RawActualCoefficientChangeConsumer', 'actualCoordinateChangeConsumer'),
    ('ComputedCoefficientBoundaryTarget', 'computedCoefficientBoundaryTarget',
     'RawComputedCoefficientBoundaryConsumer', 'computedCoefficientBoundaryConsumer'),
]:
    t = (root / 'source' / (target + '.lean')).read_text()
    t = t.split('def ' + definition + ' : Prop :=', 1)[1].split('\nend Poincare4D.ActualSheetCoefficients', 1)[0]
    c = (root / 'source' / (consumer + '.lean')).read_text()
    c = c.split('theorem ' + theorem + ' :', 1)[1].split(':= ' + definition + '_holds', 1)[0]
    assert t.split() == c.split(), consumer

checkpoint_counts = []
for name in ['CP1', 'CP2', 'CP3']:
    cp = json.loads((root / (name + '.json')).read_text())
    checkpoint_counts.append(cp['audited_declarations'])
    for module, rec in cp['records'].items():
        file = pathlib.Path(rec['receipt'])
        assert hashof(file) == rec['receipt_sha256']
        r = json.loads(file.read_text())
        assert r['exit_code'] == 0
        assert rec['source_sha256'] == r['source_sha256'] == final_data[module]['source_sha256']
        assert rec['olean_sha256'] == r['olean_sha256'] == final_data[module]['olean_sha256']

for rec in json.loads((root / 'environment/reference-inputs.json').read_text()):
    if 'module' in rec:
        for pk, hk in [('source', 'source_sha256'), ('olean', 'olean_sha256'),
                       ('receipt', 'receipt_sha256')]:
            assert hashof(pathlib.Path(rec[pk])) == rec[hk], (rec['module'], pk)
        assert resolve(rec['module']) == pathlib.Path(rec['olean'])
        rr = json.loads(pathlib.Path(rec['receipt']).read_text())
        assert rr['exit_code'] == 0
        want = rr['source_sha256']
        if isinstance(want, dict):
            want = want[rec['module'] + '.lean']
        assert want == rec['source_sha256']
    else:
        assert hashof(pathlib.Path(rec['path'])) == rec['sha256']

previous = json.loads((root / 'environment/predecessor-preservation.json').read_text())
mf = pathlib.Path(previous['manifest'])
assert hashof(mf) == previous['manifest_sha256']
for rel, want in json.loads(mf.read_text()).items():
    assert hashof(pathlib.Path(previous['scope']) / rel) == want, rel
task = json.loads((root / 'environment/task.json').read_text())
assert hashof(pathlib.Path(task['task'])) == task['sha256']

gate = final_data['AuditActualSheetCoefficientFinal']
log = pathlib.Path(gate['log_path']).read_text()
counts, names = collections.Counter(), set()
private = generated = 0
for line in log.splitlines():
    if not line.startswith('AUDIT\t'):
        continue
    _, module, name, is_private, is_generated, axioms = line.split('\t')
    assert name not in names and module in modules
    names.add(name)
    counts[module] += 1
    private += is_private == 'true'
    generated += is_generated == 'true'
    assert set(re.findall(r'[A-Za-z_][A-Za-z_0-9.]*', axioms)) <= {
        'propext', 'Classical.choice', 'Quot.sound'}, (name, axioms)
assert set(counts) == set(modules) - gates
for module, count in counts.items():
    assert f'\nMODULE\t{module}\t{count}\n' in log
assert f'\nCOUNT\t{len(names)}\n' in log
for g in gates - {'AuditActualSheetCoefficientFinal'}:
    assert f'\nGATE_IMPORTED\t{g}\t0\n' in log
assert '\nGATE_CURRENT\tAuditActualSheetCoefficientFinal\t0\n' in log
assert '\nSTD3\t#[propext, Classical.choice, Quot.sound]\n' in log
assert checkpoint_counts[-1] == len(names)

tool = json.loads((root / 'environment/toolchain.json').read_text())
assert tool['exit_code'] == 0 and '4.35.0,' in tool['stdout'] and 'Release' in tool['stdout']
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in tool['stdout']
assert tool['lean_sha256'] == hashof(pathlib.Path(cfg['lean']))

result = dict(
    status='AUTHOR_COMPILED_ACTUAL_ORIGINAL_SHEET_LOCAL_COEFFICIENTS_STD3_SAFETY_PASS',
    verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    final_receipts=finals, all_attempts=attempts,
    checkpoint_counts=checkpoint_counts,
    audited_declarations=len(names), module_counts=dict(counts),
    private_declarations=private, generated_declarations=generated,
    allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
    unsafe_partial_implementedBy_owned_axioms=False,
    frozen_targets_unchanged=True, expanded_raw_consumers_exact=True,
    predecessor_manifest_unchanged=True, predecessor_files_verified=previous['files_verified'],
    temporary_core_inputs_remaining=[],
    final='Poincare4D.ActualSheetCoefficients.actualSheetCoefficientFinal',
    raw_inputs=['Original smooth injective sphere immersions into the same actual half-space 4D model',
                'Actual equality-transported complementary derivative ranges at every meeting',
                'Finite actual common image and actual fixed sheet whiskers',
                'Zero actual whiskered-label sum with computed original-sheet chart coefficients',
                'For coordinate changes: actual smooth germs, source-point agreements, positive actual Jacobian determinants'],
    arbitrary_sign_input=False, extra_matrix_invertibility_input=False,
    global_oriented_intersection_coefficient_identified=False,
    actual_group_ring_vanishing_produced=False,
    ambient_Boundaryless_assumption=False,
    original_freedman_theorem_complete=False,
    remaining_dag=['Global source/ambient orientation and chart convention comparison',
                   'Comparison with actual oriented geometric/whiskered group-ring intersection invariant',
                   'Actual labelled vanishing producer in the original working component',
                   'Whole two-corner collar/rounding (C3) and manifold-relative immersion (C2)',
                   'Smooth immersed/framed/embedded Whitney disks, relative framing and disjointness',
                   'DET/Whitney moves, actual geometric cancellation, same-W product and original theorem'],
    verification_script_sha256=hashof(pathlib.Path(__file__)))
(root / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
manifest = {}
for folder in ['source', 'build', 'environment', 'objects']:
    for p in sorted((root / folder).rglob('*')):
        if p.is_file():
            manifest[str(p.relative_to(root))] = hashof(p)
for name in ['CP1.json', 'CP2.json', 'CP3.json', 'verification.json', 'REPORT.md', 'HANDOFF.md']:
    p = root / name
    assert p.is_file(), name
    manifest[name] = hashof(p)
(root / 'MANIFEST.json').write_text(json.dumps(manifest, indent=2) + '\n')
(root / 'MANIFEST.sha256').write_text(hashof(root / 'MANIFEST.json') + '  MANIFEST.json\n')
print(json.dumps({k: result[k] for k in [
    'status', 'checkpoint_counts', 'audited_declarations', 'module_counts',
    'private_declarations', 'generated_declarations', 'temporary_core_inputs_remaining']}, indent=2))
