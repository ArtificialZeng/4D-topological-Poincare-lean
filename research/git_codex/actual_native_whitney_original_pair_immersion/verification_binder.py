#!/usr/bin/env python3
"""Bind the exact original pair collar and relative lens immersion."""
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
secondary_env = Path(env['secondary_environment']['path'])
secondary = read(secondary_env)
assert digest(secondary_env) == env['secondary_environment']['sha256']
extra = [Path(p) for p in secondary['LEAN_PATH'].split(':') if Path(p) not in parent_paths]
assert extra == [Path(p) for p in env['added_dependency_paths']]
assert paths == [root / 'objects', root / 'source', *parent_paths, *extra]
assert env['explicit_module_aliases'] == secondary['explicit_module_aliases']
assert env['watchdog'] == secondary['watchdog']
assert env['lean'] == secondary['lean']
assert env['watchdog'] == parent['watchdog']
assert env['watchdog']['timeout_seconds'] == 240
assert env['watchdog']['rss_limit_bytes'] == 8589934592
assert env['explicit_module_aliases'] == parent['explicit_module_aliases']
assert env['lean'] == parent['lean']
assert digest(driver) == digest(parent_env.with_name('build.py'))
initial_config = Path(env['initial_environment']['path'])
assert digest(initial_config) == env['initial_environment']['sha256']
initial = read(initial_config)
assert initial['explicit_module_aliases'] == env['explicit_module_aliases']
assert initial['watchdog'] == env['watchdog'] and initial['lean'] == env['lean']
accepted_environments = {digest(initial_config), digest(config_path)}


def first_object(module, search=paths):
    relative = Path(module.replace('.', '/') + '.olean')
    return next(p / relative for p in [*search, lean_lib] if (p / relative).is_file())


for alias, record in env['explicit_module_aliases'].items():
    obj = first_object(alias)
    assert obj == first_object(alias, parent_paths)
    assert digest(obj) == record['sha256'] == digest(record['original_object'])

def verify_inherited_row(row):
    assert digest(row['source']) == row['source_sha256']
    assert digest(row['receipt']) == row['receipt_sha256']
    assert digest(first_object(row['module'])) == row['object_sha256']


pv = Path(env['secondary_verification']['path'])
assert digest(pv) == env['secondary_verification']['sha256']
null, = (r for r in read(pv)['accepted'] if r['module']=='NativeWhitneyNullCircleImmersionCore')
verify_inherited_row(null)
parent_root = parent_env.parent.parent
collar_source = parent_root / 'source/NativeWhitneyOriginalPairCollarCore.lean'
collar_receipt = Path(env['pair_core_receipt']['path'])
assert digest(collar_receipt) == env['pair_core_receipt']['sha256']
collar = read(collar_receipt)
assert collar['exit_code'] == collar['raw_exit_code'] == 0 and collar['watchdog_reason'] is None
assert collar['environment_sha256'] == digest(parent_env) == digest(collar['environment_snapshot'])
assert digest(collar_source) == collar['source_sha256'] == digest(collar['source_snapshot'])
assert digest(collar['log_path']) == collar['log_sha256']
assert not re.search(r'warning:|error:|sorryAx', Path(collar['log_path']).read_text())
assert digest(first_object(collar['module'])) == collar['olean_sha256']
collar_verification = parent_root / 'VERIFICATION.json'
if collar_verification.exists():
    final_collar, = (r for r in read(collar_verification)['accepted']
                     if r['module']=='NativeWhitneyOriginalPairCollarCore')
    verify_inherited_row(final_collar)
    assert final_collar['object_sha256'] == collar['olean_sha256']

gate_module = 'AuditNativeWhitneyOriginalPairImmersion'
groups = ('NativeWhitneyOriginalPairImmersion',)
expected = {prefix+suffix for prefix in groups for suffix in ('Target','Literal','Transfer','Core')} | {gate_module}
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
    assert digest(row['environment_snapshot']) == row['environment_sha256']
    assert row['environment_sha256'] in accepted_environments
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
for name, row in accepted.items():
    assert digest(row['first_object']) == row['object_sha256']
    expected_environment = initial_config if name.endswith(('Target','Literal','Transfer')) else config_path
    assert row['environment_sha256'] == digest(expected_environment)
for m in expected:
    assert all(not (p / (m + '.olean')).exists() and not (p / (m + '.lean')).exists()
               for p in [*parent_paths, *extra, lean_lib])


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
            assert obj == first_object(name, [*parent_paths, *extra])
        direct_imports[m][name] = {'first_object': str(obj), 'sha256': digest(obj)}
    stripped = re.sub(r'/-.*?-/', '', code, flags=re.S)
    stripped = re.sub(r'--[^\n]*|#print axioms[^\n]*|"[^"]*"', '', stripped)
    assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', stripped), m

task = read(integration / 'coord/lead/tasks' / env['task_id'] / 'task.json')
pins = {}
proof = accepted['NativeWhitneyOriginalPairImmersionTransfer']
for mod in ('NativeWhitneyOriginalPairImmersionTarget','NativeWhitneyOriginalPairImmersionLiteral'):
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
assert (suppliers, exact, literals) == (6, 1, 1)
assert len(re.findall(r'^AUDIT ', gate_log, re.M)) == owned
assert len(re.findall(r'^SUPPLIED ', gate_log, re.M)) == exact
provider_rows = re.findall(r'^PROVIDER (\S+) (\S+)$', gate_log, re.M)
assert len(provider_rows) == suppliers == len(set(provider_rows))
providers = [{'module':m,'name':n,'object':str(first_object(m)),'sha256':digest(first_object(m))}
             for m,n in provider_rows]
result = dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_NATIVE_WHITNEY_ORIGINAL_PAIR_IMMERSION', author='/root/retained_whitney_lens_filling',
    task=env['task_id'], at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=list(accepted.values()), accepted_mathematical_modules=4, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3,
    suppliers=providers, direct_imports=direct_imports,
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(r['exit_code'] != 0 for r in attempts),
    guard_hits=sum(bool(r['watchdog_reason']) for r in attempts),
    same_original_matched_pair_supplies_actual_collar=True,
    unchanged_null_circle_and_relative_native_lens_immersion=True,
    exact_original_corner_and_boundary_reads_retained=True,
    framing_obstruction_zero_proved=False, original_theorem_complete=False)
output = root / 'VERIFICATION.json'
output.write_text(json.dumps(result,indent=2)+'\n')
print('PASS',len(accepted),'modules; closure',closure,'VERIFICATION',digest(output))
