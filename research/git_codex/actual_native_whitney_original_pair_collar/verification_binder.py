#!/usr/bin/env python3
"""Bind the same original matched pair and the assembled embedded Whitney collar."""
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
raw_record = env['raw_geometry_environment']
raw_environment = Path(raw_record['path'])
assert digest(raw_environment) == raw_record['sha256']
raw_config = read(raw_environment)
raw_paths = [Path(p) for p in raw_config['LEAN_PATH'].split(':')]
extra = [Path(p) for p in raw_config['explicit_after_parent_paths']]
assert raw_paths == [root / 'objects', root / 'source', *parent_paths, *extra]
raw_extra = []
for item in raw_config['supplemental_environments']:
    supplemental = Path(item['path'])
    assert digest(supplemental) == item['sha256']
    for q in map(Path, read(supplemental)['LEAN_PATH'].split(':')):
        if q not in parent_paths and q not in raw_extra:
            raw_extra.append(q)
assert extra == raw_extra
overlay_record = env['core_overlay_environment']
overlay_environment = Path(overlay_record['path'])
assert digest(overlay_environment) == overlay_record['sha256']
overlay = [Path(p) for p in env['core_overlay_paths']]
assert overlay == [q for q in map(Path, read(overlay_environment)['LEAN_PATH'].split(':'))
    if q not in raw_paths]
assert paths == [*raw_paths, *overlay]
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

for name in ('actual_native_whitney_original_edge_corner_read',
             'actual_native_whitney_middle_edge_rooms',
             'actual_native_whitney_middle_arc_data',
             'actual_native_whitney_complete_edge_strip',
             'actual_native_whitney_corner_edge_eqon',
             'actual_native_whitney_native_collarpaste'):
    verified = read(root.parent / name / 'VERIFICATION.json')
    assert verified['standard_axioms'] == std3
    assert verified['exact_targets'] >= 1 and verified['full_literals'] >= 1
bound_suppliers = {}
for module, record in env['original_pair_providers'].items():
    obj = first_object(module)
    assert obj == Path(record['object']) == first_object(module, [*parent_paths, *extra, *overlay])
    assert digest(obj) == record['object_sha256']
    receipt_path = Path(record['receipt'])
    assert digest(receipt_path) == record['receipt_sha256']
    receipt = read(receipt_path)
    assert receipt['module'] == module and receipt['exit_code'] == 0
    assert receipt['raw_exit_code'] == 0 and not receipt['watchdog_reason']
    assert obj == Path(receipt['olean_path']) and digest(obj) == receipt['olean_sha256']
    assert digest(receipt['source_snapshot']) == receipt['source_sha256']
    assert digest(receipt['log_path']) == receipt['log_sha256']
    bound_suppliers[module] = dict(record, source_sha256=receipt['source_sha256'])
gate_module = 'AuditNativeWhitneyOriginalPairCollar'
groups = ('NativeWhitneyOriginalPairCollar',)
expected = {prefix+suffix for prefix in groups for suffix in ('Target','Literal','Geometry','Edge','Core')} | {gate_module}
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
    expected_env = raw_environment if m.endswith(('Target','Literal','Geometry')) else config_path
    assert digest(row['environment_snapshot']) == row['environment_sha256'] == digest(expected_env)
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
               for p in [*parent_paths, *extra, *overlay, lean_lib])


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
            assert obj == first_object(name, [*parent_paths, *extra, *overlay])
        direct_imports[m][name] = {'first_object': str(obj), 'sha256': digest(obj)}
    stripped = re.sub(r'/-.*?-/', '', code, flags=re.S)
    stripped = re.sub(r'--[^\n]*|#print axioms[^\n]*|"[^"]*"', '', stripped)
    assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', stripped), m

task = read(integration / 'coord/lead/tasks' / env['task_id'] / 'task.json')
env_relpath = config_path.relative_to(base).as_posix()
for repo, key in ((base, 'raw_freeze_commit'), (integration, 'raw_source_commit')):
    blob = subprocess.check_output(['git','-C',str(repo),'show',task[key]+':'+env_relpath])
    assert blob == raw_environment.read_bytes()
pins = {}
proof = accepted['NativeWhitneyOriginalPairCollarCore']
for mod in ('NativeWhitneyOriginalPairCollarTarget','NativeWhitneyOriginalPairCollarLiteral'):
    row = accepted[mod]
    assert row['finished_at'] <= proof['started_at']
    src = Path(row['source'])
    path = src.relative_to(base).as_posix()
    pins[mod] = {'proof':task['raw_freeze_commit'], 'source':task['raw_source_commit']}
    for repo, key in ((base, 'proof'), (integration, 'source')):
        blob = subprocess.check_output(['git','-C',str(repo),'show',pins[mod][key]+':'+path])
        assert blob == src.read_bytes()
gate_log = Path(accepted[gate_module]['log']).read_text()
summary, = re.findall(r'^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]$', gate_log, re.M)
owned, private, generated, closure, suppliers, exact, literals = map(int, summary)
assert (suppliers, exact, literals) == (9, 1, 1)
assert len(re.findall(r'^AUDIT ', gate_log, re.M)) == owned
assert len(re.findall(r'^SUPPLIED ', gate_log, re.M)) == exact
provider_rows = re.findall(r'^PROVIDER (\S+) (\S+)$', gate_log, re.M)
assert len(provider_rows) == suppliers == len(set(provider_rows))
providers = [{'module':m,'name':n,'object':str(first_object(m)),'sha256':digest(first_object(m))}
             for m,n in provider_rows]
result = dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_NATIVE_WHITNEY_ORIGINAL_PAIR_COLLAR', author='/root/actual_whitney_collar_route',
    task=env['task_id'], at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=list(accepted.values()), accepted_mathematical_modules=5, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3,
    suppliers=providers, direct_imports=direct_imports,
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(r['exit_code'] != 0 for r in attempts),
    guard_hits=sum(bool(r['watchdog_reason']) for r in attempts),
    bound_parent_suppliers=bound_suppliers, exact_raw_pins=pins,
    same_original_pair_and_circle_retained=True, actual_original_middle_charts_proved=True,
    four_actual_corner_reads_and_overlap_equalities_proved=True,
    completed_original_whitney_edges_proved=True, smooth_embedded_original_collar_proved=True,
    exact_boundary_and_corner_reads_proved=True, native_interior_and_rank_proved=True,
    framing_obstruction_zero_proved=False, original_theorem_complete=False)
output = root / 'VERIFICATION.json'
output.write_text(json.dumps(result,indent=2)+'\n')
print('PASS',len(accepted),'modules; closure',closure,'VERIFICATION',digest(output))
