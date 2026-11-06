#!/usr/bin/env python3
"""Bounded source/object/receipt provenance for the original joint framed family."""
from pathlib import Path
import datetime, hashlib, json, re, subprocess

root = Path(__file__).resolve().parent
base = root.parents[2]
integration = base.parent / 'integration'
digest = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
envpath = root / 'environment/environment.json'
env = read(envpath)
driver = root / 'environment/build.py'
parentpath = Path(env['parent_environment']['path'])
parent = read(parentpath)
paths = [Path(x) for x in env['LEAN_PATH'].split(':')]
parentpaths = [Path(x) for x in parent['LEAN_PATH'].split(':')]
old = root.parent / 'actual_original_whitney_thickened_family'
added = [old / 'objects', old / 'source']
assert paths == [root / 'objects', root / 'source', *parentpaths, *added]
assert digest(parentpath) == env['parent_environment']['sha256']
assert env['lean'] == parent['lean']
assert env['watchdog'] == parent['watchdog']
assert env['watchdog']['timeout_seconds'] == 240
assert env['watchdog']['rss_limit_bytes'] == 8589934592
assert digest(driver) == digest(parentpath.with_name('build.py'))
assert env['explicit_module_aliases'] == parent['explicit_module_aliases']
leanlib = Path(env['lean']).parent.parent / 'lib/lean'
def first(module, search=paths):
    rel = Path(module.replace('.', '/') + '.olean')
    return next(d / rel for d in [*search, leanlib] if (d / rel).is_file())
def blob(repo, commit, path):
    return subprocess.check_output(['git', '-C', str(repo), 'show', commit + ':' + path])
for alias, record in env['explicit_module_aliases'].items():
    assert first(alias) == first(alias, parentpaths)
    assert digest(first(alias)) == record['sha256'] == digest(record['original_object'])

modules = {
    'OriginalWhitneyJointFramedFamilyTarget', 'OriginalWhitneyJointFramedFamilyLiteral',
    'OriginalWhitneyJointFramedAtCore', 'OriginalWhitneyJointFramedFamilyAdapter',
    'OriginalWhitneyJointFramedNormalization', 'OriginalWhitneyJointFramedFamilyCore',
    'OriginalWhitneyJointFramedFamilyMain', 'AuditOriginalWhitneyJointFramedFamily'}
assert {f.stem for f in (root / 'source').glob('*.lean')} == modules
suppliers = {}
for scope, pin, verification in [
    ('actual_native_whitney_joint_framed_replacement_from_pair',
     '80fbe74e784055560a93c4ae5bf6a7b0eb4ae709',
     '674ce2aca0fddcfe3d472f2f275fb54bdec6108bc9a5e143ab6bc764c3da52b2'),
    ('actual_original_whitney_thickened_family', '0fae821db',
     '480cd5105962d8124688a09eb49001f062a5f09813d7246702bdd9ab132a8771')]:
    vp = root.parent / scope / 'VERIFICATION.json'
    assert digest(vp) == verification
    v = read(vp)
    assert not v['original_theorem_complete']
    for entry in v['accepted']:
        module = entry['module']
        if module.startswith('Audit'):
            continue
        src = Path(entry['source'])
        obj = first(module)
        assert obj == Path(entry['first_object'])
        assert digest(obj) == entry['object_sha256']
        assert digest(src) == entry['source_sha256']
        assert blob(integration, pin, src.relative_to(base).as_posix()) == src.read_bytes()
        rp = Path(entry['receipt'])
        r = read(rp)
        assert digest(rp) == entry['receipt_sha256']
        assert r['exit_code'] == 0 and not r['watchdog_reason']
        assert r['source_sha256'] == r['source_sha256_after'] == digest(r['source_snapshot']) == digest(src)
        assert r['olean_sha256'] == digest(obj)
        assert digest(r['log_path']) == r['log_sha256']
        assert not re.search(r'\bwarning:|\berror:|sorryAx', Path(r['log_path']).read_text())
        suppliers[module] = dict(source=str(src), source_sha256=digest(src), source_pin=pin,
            object=str(obj), object_sha256=digest(obj), receipt=str(rp), receipt_sha256=digest(rp),
            inherited_verification_sha256=verification)

attempts = []
accepted = {}
for rp in sorted((root / 'build').glob('*.json')):
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-\d{3,}\.json', rp.name):
        continue
    r = read(rp)
    module = r['module']
    assert module in modules
    src = root / 'source' / (module + '.lean')
    obj = root / 'objects' / (module + '.olean')
    assert r['command'] == [env['lean'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000',
        '--root=' + str(root / 'source'), str(src), '-o', str(obj)]
    assert r['cwd'] == str(root) and r['wrapper_sha256'] == digest(driver)
    assert r['environment_sha256'] == r['environment_sha256_after'] == digest(envpath)
    assert digest(r['environment_snapshot']) == digest(envpath)
    assert digest(r['source_snapshot']) == r['source_sha256'] == r['source_snapshot_sha256']
    assert digest(r['log_path']) == r['log_sha256']
    log = Path(r['log_path']).read_text()
    r.update(receipt=str(rp), receipt_sha256=digest(rp), source=str(src),
        log=r['log_path'], warnings=len(re.findall(r'\bwarning:', log)))
    attempts.append(r)
    if r['exit_code'] == 0 and r['source_sha256'] == digest(src) and not r['warnings']:
        assert r['raw_exit_code'] == 0 and not r['watchdog_reason'] and not r['timed_out']
        assert r['source_sha256_after'] == digest(src)
        assert not re.search(r'\berror:|sorryAx', log)
        assert obj == first(module) == Path(r['olean_path'])
        r.update(first_object=str(obj), object_sha256=r['olean_sha256'])
        accepted[module] = r
assert set(accepted) == modules
for r in accepted.values():
    assert digest(r['first_object']) == r['object_sha256']

freeze = read('/tmp/freedman_actual_original_whitney_joint_framed_family_freeze_refs.json')
frozen = {}
for module in ['OriginalWhitneyJointFramedFamilyTarget', 'OriginalWhitneyJointFramedFamilyLiteral']:
    src = root / 'source' / (module + '.lean')
    rel = src.relative_to(base).as_posix()
    assert blob(base, freeze['proof'], rel) == src.read_bytes() == blob(integration, freeze['source'], rel)
    frozen[module] = dict(source_sha256=digest(src), proof=freeze['proof'], source=freeze['source'])
freeze_epoch = int(subprocess.check_output(['git','-C',str(base),'show','-s','--format=%ct',freeze['proof']]))
for r in attempts:
    if r['module'] not in frozen:
        assert datetime.datetime.fromisoformat(r['started_at']).timestamp() >= freeze_epoch

direct = {}
for module in modules:
    for name in re.findall(r'^import\s+([A-Za-z0-9_.]+)', (root/'source'/(module+'.lean')).read_text(), re.M):
        obj = first(name)
        if name not in modules:
            expected = first(name, parentpaths + added)
            assert obj == expected
        direct[name] = dict(object=str(obj), object_sha256=digest(obj))

audit = accepted['AuditOriginalWhitneyJointFramedFamily']
text = Path(audit['log_path']).read_text()
m = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3', text)
assert m
owned, private, generated, closure, supplier_count, targets, literals = map(int, m.groups())
assert targets == 2 and literals == 1 and supplier_count == 6
required = re.findall(r'^PROVIDER (\S+) (\S+)$', text, re.M)
assert len(required) == 6
assert not re.search(r'\bsorry\b|\badmit\b|sorryAx', '\n'.join(f.read_text() for f in (root/'source').glob('*.lean')))
result = dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_EXACT_ORIGINAL_JOINT_FRAMED_FAMILY',
    author='/root with /root/corner_germs At-layer', task=env['task_id'],
    at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=[accepted[m] for m in sorted(accepted)],
    accepted_mathematical_modules=sorted(modules-{'AuditOriginalWhitneyJointFramedFamily'}),
    accepted_gate_modules=['AuditOriginalWhitneyJointFramedFamily'], owned=owned, private=private,
    generated=generated, actual_closure=closure, exact_targets=targets, full_literals=literals,
    standard_axioms=['propext','Classical.choice','Quot.sound'], suppliers=required,
    direct_imports=direct, bound_parent_suppliers=suppliers, exact_raw_pins=frozen,
    parent_environment=env['parent_environment'], appended_paths=list(map(str,added)),
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(r['exit_code'] != 0 for r in attempts),
    warning_attempts=sum(r['warnings'] > 0 for r in attempts),
    guard_hits=sum(bool(r['watchdog_reason']) for r in attempts),
    original_T_hT_w_selected_repaired_family_application_proved=True,
    same_original_witnesses_and_all_prior_fields_retained=True,
    actual_finite_repaired_expanded_ledger_supplied=True,
    no_new_original_geometric_hypotheses=True,
    simultaneous_disjointness_of_distinct_pair_disks_claimed=False,
    actual_cap_finger_composition_or_embedded_whitney_DET_proved=False,
    independent_recompile=False, original_theorem_complete=False)
(root/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['status','owned','private','generated','actual_closure','exact_targets','full_literals','official_compiler_calls','failed_attempts','warning_attempts','guard_hits']}))
