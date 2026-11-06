#!/usr/bin/env python3
"""Bind the exact native Whitney lens cleanup, same-germ homotopy and isolated packet."""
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
peer = Path(env['exact_new_peer_extension']['scope'])
peer_scope_paths = [peer / 'objects', peer / 'source']
extra = [*peer_scope_paths, *map(Path, env['exact_new_peer_extension']['transitive_directories'])]
base_path = [root / 'objects', root / 'source', *parent_paths]
assert paths == [*base_path, *extra]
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

for pin in env['existing_native_clean_suppliers']:
    mod = pin['module']
    assert digest(pin['source']) == pin['source_sha256']
    assert digest(pin['receipt']) == pin['receipt_sha256']
    assert digest(pin['log']) == pin['log_sha256']
    assert Path(pin['log']).read_text().count('warning:') == pin['inherited_style_warnings']
    assert first_object(mod) == Path(pin['object'])
    assert digest(pin['object']) == pin['object_sha256']
    r = read(pin['receipt'])
    assert r['exit_code'] == 0 and r['source_sha256'] == pin['source_sha256']
    assert r['olean_sha256'] == pin['object_sha256']

peer_module = env['exact_new_peer_extension']['proof_module']
peer_source = peer / 'source' / (peer_module + '.lean')
peer_object = first_object(peer_module)
assert peer_object == extra[0] / (peer_module + '.olean')
assert not any((p / (peer_module + '.olean')).exists() for p in base_path)
peer_matches = []
for candidate in sorted((peer / 'build').glob(peer_module + '-*.json')):
    rr = read(candidate)
    if rr['exit_code'] == 0 and rr['source_sha256'] == digest(peer_source) and rr['olean_sha256'] == digest(peer_object):
        peer_matches.append((candidate, rr))
assert peer_matches, 'No current source-bound peer inclusion-transport proof'
peer_receipt, transport = peer_matches[-1]
assert Path(transport['olean_path']) == peer_object
assert digest(transport['source_snapshot']) == transport['source_sha256']
assert digest(transport['log_path']) == transport['log_sha256']
assert not re.search(r'warning:|error:|sorryAx', Path(transport['log_path']).read_text())
peer_pin = dict(module=peer_module, source=str(peer_source), source_sha256=transport['source_sha256'],
    receipt=str(peer_receipt), receipt_sha256=digest(peer_receipt), object=str(peer_object),
    object_sha256=transport['olean_sha256'], log=transport['log_path'], log_sha256=transport['log_sha256'])

gate_module = 'AuditNativeWhitneyInteriorClean'
groups = ('NativeWhitneyInteriorClean',)
expected = {prefix+suffix for prefix in groups for suffix in ('Target','Literal','Core')} | {gate_module}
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
    if row['environment_sha256'] != digest(config_path):
        earlier = read(row['environment_snapshot'])
        comparable = dict(env)
        if receipt_path.name == 'NativeWhitneyInteriorCleanTarget-001.json':
            assert row['exit_code'] != 0
            comparable.pop('exact_new_peer_extension')
            comparable['LEAN_PATH'] = ':'.join(map(str,base_path))
        else:
            assert receipt_path.name in {'NativeWhitneyInteriorCleanTarget-002.json',
                'NativeWhitneyInteriorCleanLiteral-001.json','NativeWhitneyInteriorCleanCore-001.json'}
            comparable['exact_new_peer_extension'] = dict(env['exact_new_peer_extension'])
            comparable['exact_new_peer_extension'].pop('transitive_directories')
            comparable['LEAN_PATH'] = ':'.join(map(str,[*base_path,*peer_scope_paths]))
        assert earlier == comparable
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
proof = accepted['NativeWhitneyInteriorCleanCore']
for mod in ('NativeWhitneyInteriorCleanTarget','NativeWhitneyInteriorCleanLiteral'):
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
result = dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_NATIVE_INTERIOR_CLEAN', author='/root/review_full_whitney_thickenings',
    task=env['task_id'], at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=list(accepted.values()), accepted_mathematical_modules=3, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3,
    suppliers=providers, direct_imports=direct_imports, reused_exact_self_transverse_transport=peer_pin,
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(r['exit_code'] != 0 for r in attempts),
    guard_hits=sum(bool(r['watchdog_reason']) for r in attempts),
    same_actual_lens_and_protected_compact_K=True,
    actual_native_self_transverse_maintained=True,
    whole_frontier_clean_against_entire_lens=True,
    no_triple_preimages=True,
    literal_edge_parameterizations_preserved=True,
    actual_ambient_isolated_double_point_packet=True,
    all_representative_feet_in_source_interior=True,
    all_time_interior_homotopy_fixed_on_K=True,
    framing_obstruction_zero_proved=False, original_theorem_complete=False)
output = root / 'VERIFICATION.json'
output.write_text(json.dumps(result,indent=2)+'\n')
print('PASS',len(accepted),'modules; closure',closure,'VERIFICATION',digest(output))
