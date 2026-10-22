"""Read-only selected evidence validation; writes only this packet's metadata.
Never invokes Lean, changes supplier files, or scans entire dependency banks.
"""
import datetime, hashlib, json, pathlib, re

ROOT = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
load = lambda p: json.loads(pathlib.Path(p).read_text())


def pin(p, expected=None):
    p = pathlib.Path(p)
    h = sha(p)
    if expected is not None:
        assert h == expected, (str(p), expected, h)
    return {'path': str(p), 'sha256': h}


env = load(ROOT / 'environment/environment.json')
paths = [pathlib.Path(p) for p in env['LEAN_PATH'].split(':')]


def first_object(module):
    rel = pathlib.Path(*module.split('.')).with_suffix('.olean')
    return next(p / rel for p in paths if (p / rel).is_file())


attempts = []
for rp in sorted((ROOT / 'build').glob('*.json')):
    r = load(rp)
    if 'command' not in r or 'source_snapshot' not in r:
        continue
    pin(r['source_snapshot'], r['source_snapshot_sha256'])
    assert r['source_snapshot_sha256'] == r['source_sha256'] == r['source_sha256_after']
    pin(r['log_path'], r['log_sha256'])
    pin(r['environment_snapshot'], r['environment_sha256'])
    assert r['environment_sha256_after'] == r['environment_sha256']
    pin(r['wrapper_snapshot'], r['wrapper_sha256'])
    assert r['wrapper_sha256_after'] == r['wrapper_sha256']
    attempts.append({'receipt': str(rp), 'receipt_sha256': sha(rp), **r})

current = []
for sp in sorted((ROOT / 'source').glob('*.lean')):
    rs = [r for r in attempts if r['module'] == sp.stem and r['exit_code'] == 0
          and r['source_sha256'] == sha(sp)]
    if sp.stem == 'AuditCoorientedBoundary':
        assert not rs
        continue
    assert rs, ('No current accepted receipt', str(sp))
    r = max(rs, key=lambda x: x['finished_at'])
    pin(r['olean_path'], r['olean_sha256'])
    assert sha(first_object(sp.stem)) == r['olean_sha256']
    log = pathlib.Path(r['log_path']).read_text()
    current.append({'module': sp.stem, 'source': pin(sp),
                    'receipt': pin(r['receipt']), 'object': pin(r['olean_path']),
                    'log': pin(r['log_path']), 'warnings': [x for x in log.splitlines() if 'warning:' in x],
                    'started_at': r['started_at'], 'finished_at': r['finished_at'],
                    'peak_rss_bytes': r['peak_rss_bytes']})

assert len(current) == 7
for name, source in [('TARGET_FREEZE.json', 'CoorientedBoundaryTarget'),
                     ('TARGET_V2_FREEZE.json', 'CoorientedBoundaryTargetV2')]:
    f = load(ROOT / name)
    assert sha(ROOT / 'source' / (source + '.lean')) == f['source_sha256']
v2 = load(ROOT / 'TARGET_V2_FREEZE.json')
final = next(r for r in current if r['module'] == 'CoorientedBoundaryFinal')
assert v2['frozen_at'] < final['started_at']
assert v2['final_proof_and_gate_sources_present'] is False
t = (ROOT / 'source/CoorientedBoundaryTargetV2.lean').read_text()
body = t.split('def actualBoundaryCoorientedPairTargetV2 : Prop :=', 1)[1].split('\nend ', 1)[0]
c = (ROOT / 'source/CoorientedBoundaryFinal.lean').read_text()
expanded = c.split('theorem exact_raw_cooriented_boundary_consumer_v2 :', 1)[1].split(' := actualBoundaryCoorientedPairTargetV2_holds', 1)[0]
assert body.split() == expanded.split()

gate = next(r for r in current if r['module'] == 'AuditCoorientedBoundaryFinal')
text = pathlib.Path(gate['log']['path']).read_text()
assert 'COORIENTED_BOUNDARY_V2_EXACT_RAW_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in text
assert 'V1_NO_T2_UNIVERSAL_CLOSURE_NOT_DISCHARGED' in text
assert text.count('EXACT_V2_TYPE ') == 2
decls = [l.split('\t') for l in text.splitlines() if l.startswith('AUDIT\t')]
count = int(re.search(r'^COUNT\t(\d+)', text, re.M)[1])
assert len(decls) == count
module_counts = {l.split('\t')[1]: int(l.split('\t')[2]) for l in text.splitlines() if l.startswith('MODULE\t')}

suppliers = []
names = ['WholeBoundaryIntegerConsumer', 'WholeBoundaryIntegerCore',
         'SphereCoorientationConsumer', 'ActualSphereCoorientation',
         'EndpointSignTransport', 'EndpointDeterminantGeometry',
         'BoundaryCutoff', 'WholeBoundarySectionFinal', 'WholeBoundarySectionConsumers']
for name in names:
    obj = first_object(name)
    bank = obj.parent.parent
    src = bank / 'source' / (name + '.lean')
    candidates = []
    for rp in (bank / 'build').glob(name + '-*.json'):
        r = load(rp)
        if r.get('exit_code') == 0 and r.get('source_sha256') == sha(src) and r.get('olean_sha256') == sha(obj):
            candidates.append((rp, r))
    assert candidates, ('No actual matching supplier receipt', name)
    rp, r = max(candidates, key=lambda x: x[1]['finished_at'])
    pin(r['source_snapshot'], r['source_snapshot_sha256'])
    assert r['source_snapshot_sha256'] == r['source_sha256_after'] == sha(src)
    pin(r['log_path'], r['log_sha256'])
    pin(r.get('environment_snapshot') or r['environment'], r['environment_sha256'])
    suppliers.append({'module': name, 'source': pin(src), 'object': pin(obj),
                      'receipt': pin(rp), 'log': pin(r['log_path']), 'first_resolution_checked': True})

(ROOT / 'SUPPLIER_PINS.json').write_text(json.dumps(suppliers, indent=2) + '\n')
result = {'status': 'PASS_EXACT_V2_ALL_OWNED', 'at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'current_accepted': current, 'all_attempts': attempts,
          'frozen_v1_unchanged': True, 'v1_no_T2_universal_closure': 'OPEN_NOT_DISCHARGED',
          'frozen_v2': v2, 'expanded_v2_literal_type': 'PASS',
          'gate': {'declarations': count, 'module_counts': module_counts,
                   'private': sum('private=true' in x for x in text.splitlines() if x.startswith('AUDIT\t')),
                   'internal_generated': sum('internal=true' in x for x in text.splitlines() if x.startswith('AUDIT\t')),
                   'exact_type_results': 2, 'std3_safety': 'PASS',
                   'accepted_warning_count': sum(len(x['warnings']) for x in current),
                   'gate_warning_count': len(gate['warnings'])},
          'supplier_pins': pin(ROOT / 'SUPPLIER_PINS.json'),
          'no_dependency_rebuild_or_bank_scan': True}
(ROOT / 'VERIFICATION.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'status': result['status'], 'attempts': len(attempts),
                  'accepted': len(current), 'direct_suppliers': len(suppliers), 'gate': result['gate']}))
