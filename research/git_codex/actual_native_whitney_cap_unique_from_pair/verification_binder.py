#!/usr/bin/env python3
"""Bind the direct original signed pair assembly of unique cap crossings and finite actual Whitney self-pair feet."""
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
    'NativeWhitneyCapLedgerFromPairTarget': ('CX-ACTUAL-NATIVE-WHITNEY-CAP-LEDGER-FROM-PAIR-20261106', 'raw_freeze_commit', 'raw_source_commit'),
    'NativeWhitneyCapUniquePairsTarget': ('CX-ACTUAL-NATIVE-WHITNEY-CAP-UNIQUE-PAIRS-20261106', 'raw_freeze_commit', 'raw_source_commit'),
    'NativeWhitneyCapUniquePairsCore': ('CX-ACTUAL-NATIVE-WHITNEY-CAP-UNIQUE-PAIRS-20261106', 'proof_commit', 'source_commit'),
    'NativeWhitneySignedSmoothSpliceFromPairCore': ('CX-ACTUAL-NATIVE-WHITNEY-SIGNED-SMOOTH-SPLICE-FROM-PAIR-20261106', 'proof_commit', 'source_commit'),
    'NativeWhitneyTwistSphereReadRetainedCore': ('CX-ACTUAL-NATIVE-WHITNEY-TWIST-SPHERE-READ-RETAINED-20261106', 'proof_commit', 'source_commit'),
    'NativeWhitneyTwistNewHitTransverseCore': ('CX-ACTUAL-NATIVE-WHITNEY-TWIST-NEW-HIT-TRANSVERSE-20261106', 'proof_commit', 'source_commit'),
    'NativeWhitneyAddedMixedCellFamilyCore': ('CX-ACTUAL-NATIVE-WHITNEY-ADDED-MIXED-CELL-FAMILY-20261106', 'proof_commit', 'source_commit'),
    'NativeWhitneyCapRelativeSupportCore': ('CX-ACTUAL-NATIVE-WHITNEY-CAP-RELATIVE-SUPPORT-20261106', 'proof_commit', 'source_commit'),
    'NativeWhitneyCapPerturbSupportCore': ('CX-ACTUAL-NATIVE-WHITNEY-CAP-PERTURB-SUPPORT-20261106', 'proof_commit', 'source_commit'),
}
for module, (task_id, proof_key, source_key) in frozen_dependencies.items():
    obj = first_object(module)
    scope = obj.resolve().parent.parent
    src = scope / 'source' / (module + '.lean')
    task = read(integration / 'coord/lead/tasks' / task_id / 'task.json')
    if proof_key == 'raw_freeze_commit':
        matches = []
        for receipt in sorted((scope / 'build').glob(module + '-*.json')):
            row = read(receipt)
            if (row['exit_code'] == 0 and not row['timed_out'] and
                    row['source_sha256'] == digest(src) and row['olean_sha256'] == digest(obj)):
                matches.append(dict(row, receipt=str(receipt), receipt_sha256=digest(receipt)))
        assert matches, module
        row = matches[-1]
    else:
        manifest = read(scope / 'VERIFICATION.json')
        row, = [row for row in manifest['accepted'] if row['module'] == module]
    assert row['exit_code'] == 0 and not row['timed_out'] and not row['watchdog_reason']
    assert digest(row['receipt']) == row['receipt_sha256']
    assert digest(row['log_path']) == row['log_sha256']
    assert 'warning:' not in Path(row['log_path']).read_text()
    assert digest(row['source_snapshot']) == digest(src) == row['source_sha256']
    assert digest(obj) == row['olean_sha256']
    assert Path(row['olean_path']).resolve() == obj.resolve()
    path = src.relative_to(base).as_posix()
    for repo, key in ((base, proof_key), (integration, source_key)):
        assert subprocess.check_output(['git','-C',str(repo),'show',task[key]+':'+path]) == src.read_bytes()
    verified_dependencies[module] = dict(source=str(src), source_sha256=digest(src),
        receipt=row['receipt'], receipt_sha256=row['receipt_sha256'],
        object=str(obj), object_sha256=digest(obj),
        proof_commit=task[proof_key], source_commit=task[source_key])

for module in ('ActualSelfPairsFinal',):
    obj = first_object(module)
    scope = obj.resolve().parent.parent
    src = scope / 'source' / (module + '.lean')
    matches = []
    for receipt in sorted((scope / 'build').glob(module + '-*.json')):
        row = read(receipt)
        if (row['exit_code'] == 0 and not row['timed_out'] and not row['watchdog_reason'] and
                row['source_sha256'] == digest(src) and row['olean_sha256'] == digest(obj)):
            assert digest(row['source_snapshot']) == row['source_sha256']
            assert digest(row['log_path']) == row['log_sha256']
            assert Path(row['olean_path']).resolve() == obj.resolve()
            matches.append(receipt)
    assert matches, module
    receipt = matches[-1]
    verified_dependencies[module] = dict(source=str(src), source_sha256=digest(src),
        receipt=str(receipt), receipt_sha256=digest(receipt), object=str(obj), object_sha256=digest(obj))

gate_module = 'AuditNativeWhitneyCapUniqueFromPair'
expected = {gate_module, 'NativeWhitneyCapUniqueFromPairCore',
            'NativeWhitneyCapUniqueFromPairTarget', 'NativeWhitneyCapUniqueFromPairLiteral'}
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
proof = accepted['NativeWhitneyCapUniqueFromPairCore']
for mod in ('NativeWhitneyCapUniqueFromPairTarget','NativeWhitneyCapUniqueFromPairLiteral'):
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
result = dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_NATIVE_WHITNEY_CAP_UNIQUE_FROM_PAIR', author='/root/close_mixed_cell',
    task=env['task_id'], at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=list(accepted.values()), accepted_mathematical_modules=3, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3,
    suppliers=providers, direct_imports=direct_imports, verified_dependencies=verified_dependencies,
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(r['exit_code'] != 0 for r in attempts),
    guard_hits=sum(bool(r['watchdog_reason']) for r in attempts),
    direct_original_signed_matched_pair_same_d_c_and_actual_closed_cells=True,
    retains_both_original_endpoint_germ_pairs_and_actual_corrected_sphere_read=True,
    one_relative_replacement_with_pointwise_original_frontier_and_corrected_frontier_germ=True,
    both_original_whole_source_uniqueness_laws_and_finite_actual_cap_pairs=True,
    actual_self_pairs_double_images_and_full_two_projection_feet_are_finite=True,
    all_actual_self_pair_feet_lie_in_the_literal_lens_interior=True,
    actual_piping_or_det_proved=False,
    original_theorem_complete=False)
output = root / 'VERIFICATION.json'
output.write_text(json.dumps(result,indent=2)+'\n')
print('PASS',len(accepted),'modules; closure',closure,'VERIFICATION',digest(output))
