#!/usr/bin/env python3
"""Bind the original sphere and corrected Whitney disk closed-cell recognition at the literal added crossing."""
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
added = list(map(Path, env['added_dependency_paths']))
assert paths == [root / 'objects', root / 'source', *parent_paths, *added]
for record in env.get('supplemental_environments', []):
    assert digest(record['path']) == record['sha256']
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

verified_dependencies = {}
frozen_dependencies = {
    'NativeWhitneyAddedSphereSourceRoomTarget': ('CX-ACTUAL-NATIVE-WHITNEY-ADDED-SPHERE-SOURCE-ROOM-20261106', 'raw_freeze_commit', 'raw_source_commit'),
    'NativeWhitneyAddedSphereSourceRoomCore': ('CX-ACTUAL-NATIVE-WHITNEY-ADDED-SPHERE-SOURCE-ROOM-20261106', 'proof_commit', 'source_commit'),
    'NativeWhitneyTwistPatchDerivative': ('CX-ACTUAL-NATIVE-WHITNEY-TWIST-PATCH-TRANSITION-20261106', 'proof_commit', 'source_commit'),
}
for module, (task_id, proof_key, source_key) in frozen_dependencies.items():
    obj = first_object(module)
    scope = obj.resolve().parent.parent
    src = scope / 'source' / (module + '.lean')
    manifest = read(scope / 'VERIFICATION.json')
    rows = [row for row in manifest['accepted'] if row['module'] == module]
    row, = rows
    assert row['exit_code'] == 0 and not row['timed_out']
    assert digest(row['receipt']) == row['receipt_sha256']
    assert digest(row['log_path']) == row['log_sha256']
    assert digest(row['source_snapshot']) == digest(src) == row['source_sha256']
    assert digest(obj) == row['olean_sha256']
    assert Path(row['olean_path']).resolve() == obj.resolve()
    task = read(integration / 'coord/lead/tasks' / task_id / 'task.json')
    path = src.relative_to(base).as_posix()
    for repo, key in ((base, proof_key), (integration, source_key)):
        assert subprocess.check_output(['git','-C',str(repo),'show',task[key]+':'+path]) == src.read_bytes()
    verified_dependencies[module] = dict(source=str(src), source_sha256=digest(src),
        receipt=row['receipt'], receipt_sha256=row['receipt_sha256'],
        object=str(obj), object_sha256=digest(obj),
        proof_commit=task[proof_key], source_commit=task[source_key])

for module in ('ClosedMixedPairTarget', 'NativeComplementaryDifferenceCore',
               'IsolatedMixedPlumbingCore', 'MixedPlumbingShrink', 'ClosedMixedPairCore',
               'MixedCellGeometry', 'InteriorSelfPairs', 'ExteriorIsolation'):
    obj = first_object(module)
    obj_resolved = obj.resolve()
    scope = obj_resolved.parent.parent
    src = scope / 'source' / (module + '.lean')
    matches = []
    for receipt in sorted((scope / 'build').glob(module + '-*.json')):
        row = read(receipt)
        if (row['exit_code'] == 0 and not row['timed_out'] and
                row['source_sha256'] == digest(src) and row['olean_sha256'] == digest(obj)):
            assert digest(row['source_snapshot']) == row['source_sha256']
            assert digest(row['log_path']) == row['log_sha256']
            assert Path(row['olean_path']).resolve() == obj_resolved
            matches.append(receipt)
    assert matches, module
    receipt = matches[-1]
    verified_dependencies[module] = dict(source=str(src), source_sha256=digest(src),
        receipt=str(receipt), receipt_sha256=digest(receipt),
        matching_receipts=[dict(path=str(p),sha256=digest(p)) for p in matches],
        object=str(obj), object_sha256=digest(obj), resolved_object=str(obj_resolved))

gate_module = 'AuditNativeWhitneyAddedClosedMixedCell'
expected = {gate_module, 'NativeWhitneyAddedClosedMixedCellCore',
            'NativeWhitneyAddedClosedMixedCellTarget', 'NativeWhitneyAddedClosedMixedCellLiteral'}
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
               for p in [*parent_paths, lean_lib])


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
            assert obj.resolve() == first_object(name, [*parent_paths, *added]).resolve()
        direct_imports[m][name] = {'first_object': str(obj), 'sha256': digest(obj)}
    stripped = re.sub(r'/-.*?-/', '', code, flags=re.S)
    stripped = re.sub(r'--[^\n]*|#print axioms[^\n]*|"[^"]*"', '', stripped)
    assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', stripped), m

task = read(integration / 'coord/lead/tasks' / env['task_id'] / 'task.json')
pins = {}
proof = accepted['NativeWhitneyAddedClosedMixedCellCore']
for mod in ('NativeWhitneyAddedClosedMixedCellTarget','NativeWhitneyAddedClosedMixedCellLiteral'):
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
assert (suppliers, exact, literals) == (13, 1, 1)
assert len(re.findall(r'^AUDIT ', gate_log, re.M)) == owned
assert len(re.findall(r'^SUPPLIED ', gate_log, re.M)) == exact
provider_rows = re.findall(r'^PROVIDER (\S+) (\S+)$', gate_log, re.M)
assert len(provider_rows) == suppliers == len(set(provider_rows))
providers = [{'module':m,'name':n,'object':str(first_object(m)),'sha256':digest(first_object(m))}
             for m,n in provider_rows]
result = dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_NATIVE_WHITNEY_ADDED_CLOSED_MIXED_CELL', author='/root/review_full_whitney_thickenings',
    task=env['task_id'], at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=list(accepted.values()), accepted_mathematical_modules=3, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3,
    suppliers=providers, direct_imports=direct_imports, verified_dependencies=verified_dependencies,
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(r['exit_code'] != 0 for r in attempts),
    guard_hits=sum(bool(r['watchdog_reason']) for r in attempts),
    same_corrected_disk_original_sphere_and_literal_fitted_hit=True,
    actual_closed_polydisk_pair_inside_caller_open_room=True,
    exact_whole_sphere_and_whole_lens_source_preimages=True,
    compact_original_sphere_remainder_excluded=True,
    exact_original_physical_sheet_common_image_singleton=True,
    original_physical_native_complement_and_source_uniqueness_are_inputs=True,
    finite_simultaneous_plumbing_or_det_proved=False,
    original_theorem_complete=False)
output = root / 'VERIFICATION.json'
output.write_text(json.dumps(result,indent=2)+'\n')
print('PASS',len(accepted),'modules; closure',closure,'VERIFICATION',digest(output))
