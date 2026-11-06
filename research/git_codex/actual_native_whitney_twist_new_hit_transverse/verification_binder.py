#!/usr/bin/env python3
"""Bind the exact native mixed transversality at the new fitted Whitney hits."""
import datetime
import hashlib
import json
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parent
base = root.parents[2]
integration = base.parent / 'integration'
config_path = root / 'environment/environment.json'
driver = root / 'environment/build.py'
std3 = ['propext', 'Classical.choice', 'Quot.sound']


def read(path):
    return json.loads(Path(path).read_text())


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


env = read(config_path)
parent_env = Path(env['parent_environment']['path'])
parent = read(parent_env)
paths = [Path(p) for p in env['LEAN_PATH'].split(':')]
parent_paths = [Path(p) for p in parent['LEAN_PATH'].split(':')]
lean_lib = Path(env['lean']).parent.parent / 'lib/lean'
assert digest(parent_env) == env['parent_environment']['sha256']
extra = [Path(p) for p in env['explicit_after_parent_paths']]
assert extra == []
provider_paths = parent_paths
assert paths == [root / 'objects', root / 'source', *provider_paths]
assert env['entire_parent_preserved']
assert env['watchdog'] == parent['watchdog']
assert env['watchdog']['timeout_seconds'] == 240
assert env['watchdog']['rss_limit_bytes'] == 8589934592
assert env['explicit_module_aliases'] == parent['explicit_module_aliases']
assert env['lean'] == parent['lean']
assert digest(driver) == digest(parent_env.with_name('build.py'))


def first_object(module, search=paths):
    relative = Path(module.replace('.', '/') + '.olean')
    return next(p / relative for p in [*search, lean_lib] if (p / relative).is_file())


for alias, record in env['explicit_module_aliases'].items():
    obj = first_object(alias)
    assert obj == first_object(alias, parent_paths)
    assert digest(obj) == record['sha256'] == digest(record['original_object'])

bound_suppliers = {}
for module, pinned in env['existing_new_hit_suppliers'].items():
    obj = first_object(module)
    assert obj == Path(pinned) == first_object(module, provider_paths)
    supplier = obj.parent.parent
    src = next(p for p in [supplier / 'source' / (module+'.lean'), supplier / (module+'.lean')]
               if p.is_file())
    records = []
    for p in (supplier / 'build').glob(module+'-*.json'):
        r = read(p)
        if (r['exit_code'] == 0 and r['source_sha256'] == digest(src)
                and r['olean_sha256'] == digest(obj)):
            records.append((p,r))
    receipt_path, receipt = max(records,key=lambda x:x[1]['finished_at'])
    assert receipt['module'] == module and receipt['raw_exit_code'] == 0 and not receipt['watchdog_reason']
    assert obj == Path(receipt['olean_path'])
    assert digest(receipt['source_snapshot']) == receipt['source_sha256']
    assert digest(receipt['log_path']) == receipt['log_sha256']
    bound_suppliers[module] = dict(object=str(obj), object_sha256=digest(obj), source=str(src),
        source_sha256=receipt['source_sha256'], receipt=str(receipt_path), receipt_sha256=digest(receipt_path))
gate_module = 'AuditNativeWhitneyTwistNewHitTransverse'
groups = ('NativeWhitneyTwistNewHitTransverse',)
expected = {prefix+suffix for prefix in groups for suffix in ('Target','Literal','Core')} | {gate_module, 'NativeWhitneyTwistNewHitSphereChart', 'NativeWhitneyTwistNewHitDiskChart'}
assert {p.stem for p in (root / 'source').glob('*.lean')} == expected
attempts = []
accepted = {}
for receipt_path in sorted((root / 'build').glob('*.json')):
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-\d{3,}\.json', receipt_path.name):
        continue
    row = read(receipt_path)
    m = row['module']
    assert m in expected
    src = root / 'source' / (m + '.lean')
    obj = root / 'objects' / (m + '.olean')
    assert row['command'] == [env['lean'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000',
                              '--root=' + str(root / 'source'), str(src), '-o', str(obj)]
    assert row['cwd'] == str(root) and row['wrapper_sha256'] == digest(driver)
    assert digest(row['environment_snapshot']) == row['environment_sha256'] == digest(config_path)
    assert row['environment_sha256_after'] == row['environment_sha256']
    assert digest(row['source_snapshot']) == row['source_sha256'] == row['source_snapshot_sha256']
    assert digest(row['log_path']) == row['log_sha256']
    log = Path(row['log_path']).read_text()
    row.update(receipt=str(receipt_path), receipt_sha256=digest(receipt_path), source=str(src),
               log=row['log_path'], warnings=len(re.findall(r'\bwarning:', log)))
    attempts.append(row)
    if row['exit_code'] == 0 and row['source_sha256'] == digest(src):
        assert row['raw_exit_code'] == 0 and not row['watchdog_reason'] and not row['timed_out']
        assert row['source_sha256_after'] == row['source_sha256']
        assert row['warnings'] == 0 and not re.search(r'error:|sorryAx', log)
        assert first_object(m) == obj
        row.update(first_object=str(obj), object_sha256=row['olean_sha256'])
        accepted[m] = row
assert set(accepted) == expected
for row in accepted.values():
    assert digest(row['first_object']) == row['object_sha256']
for m in expected:
    assert all(not (p / (m + '.olean')).exists() and not (p / (m + '.lean')).exists()
               for p in [*provider_paths, lean_lib])


def source(module):
    return Path(accepted[module]['source']).read_text()


direct_imports = {}
for m in expected:
    code = source(m)
    imports = re.findall(r'^import ([A-Za-z0-9_.]+)$', code, re.M)
    direct_imports[m] = {}
    for name in imports:
        obj = first_object(name)
        if name not in expected:
            assert obj == first_object(name, provider_paths)
        direct_imports[m][name] = {'first_object': str(obj), 'sha256': digest(obj)}
    stripped = re.sub(r'/-.*?-/', '', code, flags=re.S)
    stripped = re.sub(r'--[^\n]*|#print axioms[^\n]*|"[^"]*"', '', stripped)
    assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', stripped), m

task = read(integration / 'coord/lead/tasks' / env['task_id'] / 'task.json')
pins = {}
proof = accepted['NativeWhitneyTwistNewHitTransverseCore']
derivative_modules = [accepted[m] for m in ('NativeWhitneyTwistNewHitSphereChart', 'NativeWhitneyTwistNewHitDiskChart')]
assert all(m['finished_at'] <= proof['started_at'] for m in derivative_modules)
for mod in ('NativeWhitneyTwistNewHitTransverseTarget','NativeWhitneyTwistNewHitTransverseLiteral'):
    row = accepted[mod]
    assert row['finished_at'] <= proof['started_at']
    src = Path(row['source'])
    path = src.relative_to(base).as_posix()
    pins[mod] = {'proof':task['raw_freeze_commit'], 'source':task['raw_source_commit']}
    for repo, key in ((base, 'proof'), (integration, 'source')):
        blob = subprocess.check_output(['git','-C',str(repo),'show',pins[mod][key]+':'+path])
        assert blob == src.read_bytes()
gate = accepted[gate_module]
audited_core = max(
    (r for r in attempts if r['module'] == proof['module'] and r['exit_code'] == 0
     and r['finished_at'] <= gate['started_at']),
    key=lambda r: r['finished_at'])
assert audited_core['olean_sha256'] == proof['olean_sha256']
gate_log = Path(gate['log']).read_text()
summary, = re.findall(r'^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]$', gate_log, re.M)
owned, private, generated, closure, suppliers, exact, literals = map(int, summary)
assert (suppliers, exact, literals) == (12, 1, 1)
assert len(re.findall(r'^AUDIT ', gate_log, re.M)) == owned
assert len(re.findall(r'^SUPPLIED ', gate_log, re.M)) == exact
provider_rows = re.findall(r'^PROVIDER (\S+) (\S+)$', gate_log, re.M)
assert len(provider_rows) == suppliers == len(set(provider_rows))
providers = [{'module':m,'name':n,'object':str(first_object(m)),'sha256':digest(first_object(m))}
             for m,n in provider_rows]
result = dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_NATIVE_WHITNEY_TWIST_NEW_HIT_TRANSVERSE', author='/root/actual_whitney_collar_route',
    task=env['task_id'], at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=list(accepted.values()), accepted_mathematical_modules=5, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3,
    suppliers=providers, direct_imports=direct_imports,
    audited_core_receipt=audited_core['receipt'],
    accepted_derivative_receipts=[m['receipt'] for m in derivative_modules],
    parent_environment=dict(path=str(parent_env), sha256=digest(parent_env)),
    audit_object_matches_final_core=True, attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(r['exit_code'] != 0 for r in attempts),
    guard_hits=sum(bool(r['watchdog_reason']) for r in attempts),
    bound_parent_suppliers=bound_suppliers, exact_raw_pins=pins,
    same_actual_fitted_replacement_map=True,
    explicit_original_chart_sphere_read_required=True,
    original_sphere_smooth_rank_inputs=True,
    added_source_labels_and_actual_images_injective=True,
    exact_same_corrected_chart_read_and_interior_sources=True,
    unique_original_sphere_source_at_each_added_hit=True,
    literal_chart_normal_kernel_equals_original_sphere_tangent=True,
    actual_corrected_disk_normal_derivative_bijective=True,
    actual_complementary_chart_ranges=True,
    old_or_global_mixed_disjointness_claim=False,
    actual_prescribed_winding_change_proved=False,
    framing_obstruction_zero_proved=False,
    original_theorem_complete=False)
output = root / 'VERIFICATION.json'
output.write_text(json.dumps(result,indent=2)+'\n')
print('PASS',len(accepted),'modules; closure',closure,'VERIFICATION',digest(output))
