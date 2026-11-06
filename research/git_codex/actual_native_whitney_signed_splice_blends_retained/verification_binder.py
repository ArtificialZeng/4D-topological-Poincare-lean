#!/usr/bin/env python3
"""Bind the four original all-weight nonzero Whitney certificates to the same protected original signed packet."""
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
for module in ('NativeWhitneyOriginalSignedBoundaryTarget', 'NativeWhitneySmoothBoundarySpliceTarget',
               'NativeWhitneySignedBoundaryProtectedRoomTarget', 'NativeWhitneySignedBoundaryProtectedRoomCore',
               'NativeWhitneyOriginalEndpointSignsCore', 'NativeWhitneyLowerOverlapQuotientCore',
               'NativeWhitneyUpperOverlapBlendCore', 'NativeWhitneySignedEdgePasteCore'):
    obj = first_object(module)
    provider = obj.parent.parent
    verification = provider / 'VERIFICATION.json'
    manifest = read(verification)
    row, = (r for r in manifest.get('accepted', manifest.get('accepted_bindings', [])) if r['module'] == module)
    source_path = Path(row.get('source', provider / 'source' / (module+'.lean')))
    receipt_path = base / row['receipt']
    object_sha256 = row.get('object_sha256', row.get('olean_sha256'))
    assert digest(source_path) == row['source_sha256']
    assert digest(receipt_path) == row['receipt_sha256']
    assert digest(obj) == object_sha256
    verified_dependencies[module] = dict(verification=str(verification), verification_sha256=digest(verification),
        source=str(source_path), source_sha256=row['source_sha256'], receipt=str(receipt_path),
        receipt_sha256=row['receipt_sha256'], object=str(obj), object_sha256=object_sha256)

gate_module = 'AuditNativeWhitneySignedSpliceBlendsRetained'
expected = {gate_module, 'NativeWhitneySignedSpliceBlendsOriginalCore', 'NativeWhitneySignedSpliceBlendsRetainedCore',
            'NativeWhitneySignedSpliceBlendsRetainedTarget', 'NativeWhitneySignedSpliceBlendsRetainedLiteral'}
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
            assert obj == first_object(name, [*parent_paths, *added])
        direct_imports[m][name] = {'first_object': str(obj), 'sha256': digest(obj)}
    stripped = re.sub(r'/-.*?-/', '', code, flags=re.S)
    stripped = re.sub(r'--[^\n]*|#print axioms[^\n]*|"[^"]*"', '', stripped)
    assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', stripped), m

# The original proof uses the entire old input lists and returns the identical
# original geometric record fields. The strengthened supplier only retains proofs.
def def_body(text, name):
    return text.split('def ' + name + ' : Prop :=\n', 1)[1].split('\n\n', 1)[0]

target_code = source('NativeWhitneySignedSpliceBlendsRetainedTarget')
old_sign_code = Path(verified_dependencies['NativeWhitneyOriginalSignedBoundaryTarget']['source']).read_text()
old_protected_code = Path(verified_dependencies['NativeWhitneySignedBoundaryProtectedRoomTarget']['source']).read_text()
new_sign = def_body(target_code, 'nativeWhitneyOriginalSignedBoundaryWithBlendsTarget')
old_sign = def_body(old_sign_code, 'nativeWhitneyOriginalSignedBoundaryTarget')
old_sign_tail = '        ∀ w, loop w = c (circleFrontier χ hχ w) ∧ unitLoop w = phase (loop w)'
new_sign_tail = '        (' + old_sign_tail.strip() + ') ∧'
assert new_sign.split(new_sign_tail, 1)[0] == old_sign.split(old_sign_tail, 1)[0]
assert '∀ side : Bool, signedSpliceBlendNonzero β side η' in new_sign.split(new_sign_tail, 1)[1]
new_protected = def_body(target_code, 'nativeWhitneyProtectedSignedBoundaryWithBlendsTarget')
old_protected = def_body(old_protected_code, 'nativeWhitneySignedBoundaryProtectedRoomTarget')
assert new_protected.split('    ∃ D : ProtectedOriginalSignedBoundaryData', 1)[0] == \
    old_protected.split('    Nonempty (ProtectedOriginalSignedBoundaryData', 1)[0]
old_packed = Path(verified_dependencies['NativeWhitneySignedBoundaryProtectedRoomCore']['source']).read_text()
new_packed = source('NativeWhitneySignedSpliceBlendsRetainedCore')
for start, stop in [('    Γ := Γ', '    loopRead := hLoop }'),
                    ('    toOriginalSignedBoundaryFromPairData := original', '    extensionIff := hExt }')]:
    assert new_packed.split(start, 1)[1].split(stop, 1)[0] == old_packed.split(start, 1)[1].split(stop, 1)[0]

task = read(integration / 'coord/lead/tasks' / env['task_id'] / 'task.json')
pins = {}
proof = accepted['NativeWhitneySignedSpliceBlendsOriginalCore']
for mod in ('NativeWhitneySignedSpliceBlendsRetainedTarget','NativeWhitneySignedSpliceBlendsRetainedLiteral'):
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
assert (suppliers, exact, literals) == (11, 2, 2)
assert len(re.findall(r'^AUDIT ', gate_log, re.M)) == owned
assert len(re.findall(r'^SUPPLIED ', gate_log, re.M)) == exact
provider_rows = re.findall(r'^PROVIDER (\S+) (\S+)$', gate_log, re.M)
assert len(provider_rows) == suppliers == len(set(provider_rows))
providers = [{'module':m,'name':n,'object':str(first_object(m)),'sha256':digest(first_object(m))}
             for m,n in provider_rows]
result = dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_NATIVE_WHITNEY_SIGNED_SPLICE_BLENDS_RETAINED', author='/root/retained_whitney_lens_filling',
    task=env['task_id'], at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=list(accepted.values()), accepted_mathematical_modules=4, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3,
    suppliers=providers, direct_imports=direct_imports, verified_dependencies=verified_dependencies,
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(r['exit_code'] != 0 for r in attempts),
    guard_hits=sum(bool(r['watchdog_reason']) for r in attempts),
    identical_original_raw_input_lists=True,
    identical_original_and_protected_record_fields=True,
    four_actual_all_weight_nonzero_blends_retained=True,
    same_original_pair_disk_signs_and_literal_lift=True,
    arbitrary_projected_data_claimed=False,
    native_smooth_branch_germs_proved=False,
    disk_embedding_theorem_proved=False, original_theorem_complete=False)
output = root / 'VERIFICATION.json'
output.write_text(json.dumps(result,indent=2)+'\n')
print('PASS',len(accepted),'modules; closure',closure,'VERIFICATION',digest(output))
