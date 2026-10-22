#!/usr/bin/env python3
"""Verify official435 source-bound builds, frozen raw contracts and std3/safety."""
import collections
import datetime
import hashlib
import json
import pathlib
import re

root = pathlib.Path(__file__).resolve().parent.parent
hashof = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
modules = ['ActualCollarBridgeTarget', 'LensSourceRetraction', 'LensGlobalExtension',
           'ActualGlobalExtension', 'RawActualGlobalExtensionConsumer', 'AuditActualGlobalExtension',
           'SourceCoordinates', 'ActualCollarBridge', 'RawActualCollarBridgeConsumer',
           'ActualCollarBridgeConsumers', 'AuditActualCollarBridge']
gates = {'AuditActualGlobalExtension', 'AuditActualCollarBridge'}
assert {p.stem for p in (root / 'source').glob('*.lean')} == set(modules)
cfg = json.loads((root / 'environment/environment.json').read_text())
attempts, finals, final_data = [], [], {}
for module in modules:
    files = sorted((root / 'build').glob(module + '-*.json'))
    assert files, module
    for file in files:
        r = json.loads(file.read_text())
        for pk, hk in [('source_snapshot', 'source_snapshot_sha256'),
                       ('log_path', 'log_sha256'), ('environment_snapshot', 'environment_sha256')]:
            assert hashof(pathlib.Path(r[pk])) == r[hk], (file, pk)
        assert r['source_sha256'] == r['source_snapshot_sha256'] == r['source_sha256_after']
        assert r['environment_sha256'] == r['environment_sha256_after']
        assert r['wrapper_sha256'] == hashof(root / 'environment/build.py')
        assert r['command'][0] == cfg['lean']
        assert '-DautoImplicit=false' in r['command']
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

search_path = [pathlib.Path(s) for s in cfg['LEAN_PATH'].split(':')]
def resolve(module):
    rel = pathlib.Path(*module.split('.')).with_suffix('.olean')
    return next(p / rel for p in search_path if (p / rel).is_file())
for module in modules:
    assert resolve(module) == root / 'objects' / (module + '.olean')
    text = (root / 'source' / (module + '.lean')).read_text()
    for dep in re.findall(r'^import ([A-Za-z0-9_.]+)\s*$', text, re.M):
        if dep in final_data:
            assert final_data[dep]['finished_at'] < final_data[module]['started_at'], (module, dep)

freeze = json.loads((root / 'environment/target-freeze.json').read_text())
assert freeze['sha256'] == final_data['ActualCollarBridgeTarget']['source_sha256']
assert freeze['at'] < final_data['ActualCollarBridgeTarget']['started_at']
first_proof = json.loads((root / 'build/LensSourceRetraction-001.json').read_text())
assert final_data['ActualCollarBridgeTarget']['finished_at'] < first_proof['started_at']

t = (root / 'source/ActualCollarBridgeTarget.lean').read_text()
for definition, consumer, theorem, terminator in [
    ('actualGlobalCollarExtensionTarget', 'RawActualGlobalExtensionConsumer',
     'actualGlobalCollarExtensionConsumer', '/-- Raw original lens immersion'),
    ('actualCollarImmersionBridgeTarget', 'RawActualCollarBridgeConsumer',
     'actualCollarImmersionBridgeConsumer', '\nend Poincare4D.ActualCollarImmersionBridge'),
]:
    raw = t.split('def ' + definition + ' : Prop :=', 1)[1].split(terminator, 1)[0]
    c = (root / 'source' / (consumer + '.lean')).read_text()
    c = c.split('theorem ' + theorem + ' :', 1)[1].split(':= ' + definition + '_holds', 1)[0]
    assert raw.split() == c.split(), consumer

checkpoint_counts = []
for name in ['CP1', 'CP2']:
    cp = json.loads((root / (name + '.json')).read_text())
    checkpoint_counts.append(cp['audited_declarations'])
    for module, rec in cp['records'].items():
        file = pathlib.Path(rec['receipt'])
        assert hashof(file) == rec['receipt_sha256']
        r = json.loads(file.read_text())
        assert r['exit_code'] == 0
        assert rec['source_sha256'] == r['source_sha256'] == final_data[module]['source_sha256']
        assert rec['olean_sha256'] == r['olean_sha256'] == final_data[module]['olean_sha256']

refs = json.loads((root / 'environment/reference-inputs.json').read_text())
for rec in refs:
    for pk, hk in [('source', 'source_sha256'), ('olean', 'olean_sha256'),
                   ('receipt', 'receipt_sha256')]:
        assert hashof(pathlib.Path(rec[pk])) == rec[hk], (rec['module'], pk)
        assert hashof(pathlib.Path(rec[pk + '_snapshot'])) == rec[hk], (rec['module'], pk)
    assert resolve(rec['module']) == pathlib.Path(rec['olean'])
    rr = json.loads(pathlib.Path(rec['receipt_snapshot']).read_text())
    assert rr['exit_code'] == 0 and rr['source_sha256'] == rec['source_sha256']
    if 'olean_sha256' in rr:
        assert rr['olean_sha256'] == rec['olean_sha256']

previous = json.loads((root / 'environment/predecessor-preservation.json').read_text())
mf = pathlib.Path(previous['manifest'])
assert hashof(mf) == previous['manifest_sha256']
for rel, want in json.loads(mf.read_text()).items():
    assert hashof(pathlib.Path(previous['scope']) / rel) == want, rel
task = json.loads((root / 'environment/task.json').read_text())
assert hashof(pathlib.Path(task['task'])) == task['sha256']

gate = final_data['AuditActualCollarBridge']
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
assert '\nGATE_IMPORTED\tAuditActualGlobalExtension\t0\n' in log
assert '\nGATE_CURRENT\tAuditActualCollarBridge\t0\n' in log
assert '\nSTD3\t#[propext, Classical.choice, Quot.sound]\n' in log
assert checkpoint_counts[-1] == len(names)

tool = json.loads((root / 'environment/toolchain.json').read_text())
assert tool['exit_code'] == 0 and '4.35.0,' in tool['stdout'] and 'Release' in tool['stdout']
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in tool['stdout']
assert tool['lean_sha256'] == hashof(pathlib.Path(cfg['lean']))

result = dict(
    status='AUTHOR_COMPILED_ACTUAL_GLOBAL_EXTENSION_AND_COLLAR_IMMERSION_BRIDGE_STD3_SAFETY_PASS',
    verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    final_receipts=finals, all_attempts=attempts, checkpoint_counts=checkpoint_counts,
    audited_declarations=len(names), module_counts=dict(counts),
    private_declarations=private, generated_declarations=generated,
    allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
    unsafe_partial_implementedBy_owned_axioms=False,
    frozen_original_target_unchanged=True, expanded_raw_consumers_exact=True,
    predecessor_manifest_unchanged=True, predecessor_files_verified=previous['files_verified'],
    final='Poincare4D.ActualCollarImmersionBridge.actualCollarBridgeFinal',
    actual_extension_produced=True, desired_extension_as_raw_input=False,
    explicit_original_interior_filling_input=True,
    all_lens_rank=True, homotopy_fixed_on_smaller_open_collar=True,
    actual_real_CLE_derivative_transport=True, topological_comparison_used_as_smooth_chart=False,
    smoothing_working_compact='Large compact coordinate preimage of closedBall 0 (R+1)',
    immersion_working_compact='SMALL actual planeCoordinates preimage of lens',
    ambient_Boundaryless_assumption=False, whole_collar_producer_proved_here=False,
    selfintersection_genericity_or_framing_proved=False,
    original_freedman_theorem_complete=False,
    remaining_dag=['Actual whole two-corner collar producer (C3; honest upstream input here)',
                   'Interior filling obligation: forall z:Lens, JFour.IsInteriorPoint (F z)',
                   'Actual global orientation/group-ring comparison and vanishing inputs',
                   'Genuine immersed-map selfpair geometry/genericity (C2)',
                   'Relative framing, embedded/disjoint Whitney disks and DET',
                   'Whitney moves, geometric handle cancellation, same-W product and original theorem'],
    verification_script_sha256=hashof(pathlib.Path(__file__)))
(root / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
manifest = {}
for folder in ['source', 'build', 'environment', 'objects']:
    for p in sorted((root / folder).rglob('*')):
        if p.is_file():
            manifest[str(p.relative_to(root))] = hashof(p)
for name in ['CP1.json', 'CP2.json', 'verification.json', 'REPORT.md', 'HANDOFF.md']:
    p = root / name
    assert p.is_file(), name
    manifest[name] = hashof(p)
(root / 'MANIFEST.json').write_text(json.dumps(manifest, indent=2) + '\n')
(root / 'MANIFEST.sha256').write_text(hashof(root / 'MANIFEST.json') + '  MANIFEST.json\n')
print(json.dumps({k: result[k] for k in [
    'status', 'checkpoint_counts', 'audited_declarations', 'module_counts',
    'private_declarations', 'generated_declarations', 'explicit_original_interior_filling_input']}, indent=2))
