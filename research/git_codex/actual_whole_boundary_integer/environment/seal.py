from pathlib import Path
import json, hashlib, re, datetime

r = Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
def pin(p):
    p = Path(p)
    return dict(path=str(p), resolved=str(p.resolve()), sha256=sha(p))
def write(name, data):
    (r / name).write_text(json.dumps(data, indent=2, ensure_ascii=False) + '\n')

cfg = json.loads((r/'environment/environment.json').read_text())
banks = [Path(x) for x in cfg['LEAN_PATH'].split(':')]
def selected(m):
    f = m.replace('.', '/') + '.olean'
    return next(p/f for p in banks if (p/f).exists())

versions = {'WholeBoundaryIntegerTarget':'008', 'WholeBoundaryParameter':'001',
    'WholeBoundaryIntegerCore':'002', 'WholeBoundaryIntegerConsumer':'001',
    'AuditWholeBoundaryInteger':'001'}
accepted = []
for m, v in versions.items():
    rp = r/'build'/f'{m}-{v}.json'
    d = json.loads(rp.read_text())
    src = r/'source'/f'{m}.lean'
    obj = r/'objects'/f'{m}.olean'
    assert d['exit_code'] == 0 and not d['watchdog_reason']
    assert d['source_sha256'] == d['source_sha256_after'] == sha(src)
    assert d['source_snapshot_sha256'] == sha(d['source_snapshot']) == sha(src)
    assert d['log_sha256'] == sha(d['log_path'])
    assert d['olean_sha256'] == sha(obj)
    assert selected(m).resolve() == obj.resolve()
    assert d['environment_sha256'] == d['environment_sha256_after'] == sha(r/'environment/environment.json')
    assert sha(d['environment_snapshot']) == d['environment_sha256']
    assert d['wrapper_sha256'] == d['wrapper_sha256_after'] == sha(r/'environment/build.py')
    assert sha(d['wrapper_snapshot']) == d['wrapper_sha256']
    assert 'warning:' not in Path(d['log_path']).read_text()
    accepted.append(dict(module=m, source=pin(src), object=pin(obj), receipt=pin(rp),
        log=pin(d['log_path']), started_at=d['started_at'], finished_at=d['finished_at']))
freeze = json.loads((r/'TARGET_FREEZE.json').read_text())
assert freeze['source_sha256'] == sha(r/'source/WholeBoundaryIntegerTarget.lean')
assert freeze['frozen_at'] < accepted[1]['started_at']
for a, b in zip(accepted, accepted[1:]):
    assert a['finished_at'] < b['started_at']
diagp = r.parent/'actual_whole_integer_loader_probe/DIAGNOSIS.json'
diag = json.loads(diagp.read_text())
for bind in diag['selected_named_bindings']:
    for k in ['source', 'object', 'accepted_receipt', 'log']:
        assert sha(bind[k]['path']) == bind[k]['sha256']
    assert selected(bind['module']).resolve() == Path(bind['object']['path']).resolve()
write('SUPPLIER_PINS.json', dict(loader_diagnosis=pin(diagp),
    named=diag['selected_named_bindings'], method='Selected three source/object/receipt bindings only; no whole-bank scan or dependency rebuild.'))
audit = Path(accepted[-1]['log']['path']).read_text()
assert 'WHOLE_BOUNDARY_INTEGER_EXACT_RAW_ALL_OWNED_STD3_SAFETY_PASS' in audit
count = int(re.search(r'^COUNT\t(\d+)', audit, re.M).group(1))
decls = [x for x in audit.splitlines() if x.startswith('AUDIT\t')]
assert count == len(decls) == 28
failed = []
for p in sorted((r/'build').glob('*.json')):
    d = json.loads(p.read_text())
    if 'exit_code' in d and d['exit_code'] != 0:
        failed.append(pin(p))
write('VERIFICATION.json', dict(status='PASS', verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    compiler=pin(cfg['lean']), version='Lean 4.35.0 Release', accepted=accepted,
    frozen_target=pin(r/'TARGET_FREEZE.json'), all_owned=count, private_count=sum('private=true' in x for x in decls),
    generated_nonprivate_count=sum('private=false' in x and 'internal=true' in x for x in decls),
    exact_raw_target_gate='PASS', safety='All owned including private/generated; std3, no axiom/unsafe/partial/implementedBy',
    allowed_axioms=['propext','Classical.choice','Quot.sound'], warnings=0,
    failed_preserved=failed, original_AD_consumer=True, whole_physical_frontier=True,
    actual_same_beta_e_theta=True, integer_zero_proved=False, independent_semantic_review='NOT_YET_PERFORMED',
    full_original_theorem_proved=False, human_original_semantics='NOT_REVIEWED'))
print('ALL28_VERIFICATION_PASS')
