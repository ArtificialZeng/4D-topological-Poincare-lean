#!/usr/bin/env python3
"""Source-bound official435 verification; no recompilation or foreign writes."""
import collections
import datetime
import hashlib
import json
import pathlib
import re

root = pathlib.Path(__file__).resolve().parent.parent
hashof = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
modules = ['CollarInsertionTarget', 'DiskRadialMaps', 'GenericDiskInsertion',
           'RawGenericDiskInsertionConsumer', 'AuditGenericDiskInsertion',
           'LensBoundaryFacts', 'WholeCollarInsertion', 'RawWholeCollarInsertionConsumer',
           'CollarFillingInsertionConsumers', 'AuditCollarFillingInsertion']
gates = {'AuditGenericDiskInsertion', 'AuditCollarFillingInsertion'}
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
    text = (root / 'source' / (module + '.lean')).read_text()
    assert resolve(module) == root / 'objects' / (module + '.olean')
    for dep in re.findall(r'^import ([A-Za-z0-9_.]+)\s*$', text, re.M):
        if dep in final_data:
            assert final_data[dep]['finished_at'] < final_data[module]['started_at'], (module, dep)

freeze = json.loads((root / 'environment/target-freeze-002.json').read_text())
assert freeze['sha256'] == final_data['CollarInsertionTarget']['source_sha256']
assert freeze['at'] < final_data['CollarInsertionTarget']['started_at']
first_proof = json.loads((root / 'build/DiskRadialMaps-001.json').read_text())
assert final_data['CollarInsertionTarget']['finished_at'] < first_proof['started_at']
first_target = json.loads((root / 'build/CollarInsertionTarget-001.json').read_text())
first_freeze = json.loads((root / 'environment/target-freeze.json').read_text())
assert first_target['exit_code'] != 0
assert first_freeze['sha256'] == first_target['source_sha256']
initial = pathlib.Path(first_target['source_snapshot']).read_text()
assert initial.replace('Set Plane,', 'Set WholeWhitneyCollar.Plane,') == (
    root / 'source/CollarInsertionTarget.lean').read_text()

t = (root / 'source/CollarInsertionTarget.lean').read_text()
for definition, consumer, theorem, terminator in [
    ('genericDiskInsertionTarget', 'RawGenericDiskInsertionConsumer',
     'actualGenericDiskInsertionConsumer', '\nattribute [local instance]'),
    ('wholeCollarInsertionTarget', 'RawWholeCollarInsertionConsumer',
     'actualWholeCollarInsertionConsumer', '\nend Poincare4D.CollarFillingInsertion'),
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
    assert rec['status'] == 'LIVE_AUTHOR_COMPILED_CANDIDATE_NOT_CLAIMED_MERGED'
    for pk, hk in [('source', 'source_sha256'), ('olean', 'olean_sha256'),
                   ('receipt', 'receipt_sha256')]:
        assert hashof(pathlib.Path(rec[pk])) == rec[hk], (rec['module'], pk)
        assert hashof(pathlib.Path(rec[pk + '_snapshot'])) == rec[hk], (rec['module'], pk)
    assert resolve(rec['module']) == pathlib.Path(rec['olean'])
    rr = json.loads(pathlib.Path(rec['receipt_snapshot']).read_text())
    assert rr['exit_code'] == 0
    assert rr['source_sha256'] == rec['source_sha256']
    assert rr['olean_sha256'] == rec['olean_sha256']

previous = json.loads((root / 'environment/predecessor-preservation.json').read_text())
mf = pathlib.Path(previous['manifest'])
assert hashof(mf) == previous['manifest_sha256']
for rel, want in json.loads(mf.read_text()).items():
    assert hashof(pathlib.Path(previous['scope']) / rel) == want, rel
task = json.loads((root / 'environment/task.json').read_text())
assert hashof(pathlib.Path(task['task'])) == task['sha256']

gate = final_data['AuditCollarFillingInsertion']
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
assert '\nGATE_IMPORTED\tAuditGenericDiskInsertion\t0\n' in log
assert '\nGATE_CURRENT\tAuditCollarFillingInsertion\t0\n' in log
assert '\nSTD3\t#[propext, Classical.choice, Quot.sound]\n' in log
assert checkpoint_counts[-1] == len(names)

tool = json.loads((root / 'environment/toolchain.json').read_text())
assert tool['exit_code'] == 0 and '4.35.0,' in tool['stdout'] and 'Release' in tool['stdout']
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in tool['stdout']
assert tool['lean_sha256'] == hashof(pathlib.Path(cfg['lean']))

result = dict(
    status='AUTHOR_COMPILED_GENERIC_AND_ORIGINAL_WHOLE_COLLAR_INSERTION_STD3_SAFETY_PASS',
    verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    final_receipts=finals, all_attempts=attempts, checkpoint_counts=checkpoint_counts,
    audited_declarations=len(names), module_counts=dict(counts),
    private_declarations=private, generated_declarations=generated,
    allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
    unsafe_partial_implementedBy_owned_axioms=False,
    target_qualification_repair_only=True, frozen_target_unchanged_since_repair=True,
    expanded_raw_consumers_exact=True,
    predecessor_manifest_unchanged=True, predecessor_files_verified=previous['files_verified'],
    upstream_c3_status='PINNED_LIVE_AUTHOR_COMPILED_CANDIDATE_NOT_CLAIMED_MERGED',
    final='Poincare4D.CollarFillingInsertion.collarFillingInsertionFinal',
    generic_target='Arbitrary topological Type u; no T2 or linear structure on X',
    original_raw_inputs=['Actual original TubeArcData', 'Honest supplied WholeCollar for these arcs',
                         'Original continuous disk agreeing with the same circleMap at EVERY circle point'],
    actual_Plane_open_complete_frontier_germ=True,
    unchanged_circleTime_and_corners=True,
    extra_nullity_or_extension_certificate=False,
    ambient_Boundaryless_assumption=False,
    whole_collar_producer_proved_here=False,
    source_comparison_claimed_smooth=False,
    interior_immersion_or_smoothing_proved=False,
    original_freedman_theorem_complete=False,
    remaining_dag=['Actual whole immersed two-corner collar producer (C3; explicit upstream input here)',
                   'Manifold-relative interior immersion smoothing and gluing (C2)',
                   'Actual global orientation/group-ring comparison and vanishing inputs',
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
    'private_declarations', 'generated_declarations', 'whole_collar_producer_proved_here']}, indent=2))
