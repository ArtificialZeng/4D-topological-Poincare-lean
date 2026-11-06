#!/usr/bin/env python3
"""Bind the full original Whitney thickened family, frozen contracts, and source receipts."""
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
assert digest(parent_env) == env['parent_environment']['sha256']
assert not env['explicit_after_parent_paths']
assert paths == [root / 'objects', root / 'source', *parent_paths]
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

parent_providers = (
    ('actual_original_pair_corner_thickening', 'OriginalPairCornerThickeningCore'),
    ('actual_original_signed_pair_squares', 'OriginalSignedPairSquaresCore'),
    ('actual_original_signed_whitney_corners', 'OriginalSignedCornerMain'),
)
parent_evidence = []
for scope, module in parent_providers:
    verification = root.parent / scope / 'VERIFICATION.json'
    manifest = read(verification)
    assert manifest['standard_axioms'] == std3
    row, = (p for p in manifest['accepted'] if p['module'] == module)
    assert digest(row['source']) == row['source_sha256']
    assert digest(row['receipt']) == row['receipt_sha256']
    assert first_object(module) == root.parent / scope / 'objects' / f'{module}.olean'
    assert digest(first_object(module)) == row['object_sha256']
    parent_evidence.append({'path':str(verification),'sha256':digest(verification),'module':module})

gate_module = 'AuditOriginalWhitneyThickenedFamily'
raw_modules = (
    'OriginalWhitneyThickenedAtTarget', 'OriginalWhitneyThickenedSelectedTarget',
    'OriginalWhitneyThickenedFamilyTarget', 'OriginalWhitneyThickenedFamilyLiteral',
)
expected = set(raw_modules) | {
    'OriginalWhitneyThickenedAtCore', 'OriginalWhitneyThickenedFamilyAdapter',
    'OriginalWhitneyThickenedFamilyForget', 'OriginalWhitneyThickenedNormalization',
    'OriginalWhitneyThickenedFamilyCore', 'OriginalWhitneyThickenedFamilyMain', gate_module,
}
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
            assert obj == first_object(name, parent_paths)
        direct_imports[m][name] = {'first_object': str(obj), 'sha256': digest(obj)}
    stripped = re.sub(r'/-.*?-/', '', code, flags=re.S)
    stripped = re.sub(r'--[^\n]*|#print axioms[^\n]*|"[^"]*"', '', stripped)
    assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', stripped), m

task = read(integration / 'coord/lead/tasks' / env['task_id'] / 'task.json')
pins = {}
proof = accepted['OriginalWhitneyThickenedAtCore']
for mod in raw_modules:
    row = accepted[mod]
    assert row['finished_at'] <= proof['started_at']
    src = Path(row['source'])
    path = src.relative_to(base).as_posix()
    pins[mod] = {'proof':task['raw_freeze_commit'], 'source':task['raw_source_commit']}
    for repo, key in ((base, 'proof'), (integration, 'source')):
        blob = subprocess.check_output(['git','-C',str(repo),'show',pins[mod][key]+':'+path])
        assert blob == src.read_bytes()

old = root.parent / 'actual_original_signed_whitney_corners' / 'source'
old_at = (old / 'OriginalSignedCornerAtTarget.lean').read_text().split(
    'def repairedSphereAtWithSignedCornersProperty',1)[1].split(
    '\n\ndef originalSignedCornerAtTarget',1)[0]
new_at = source('OriginalWhitneyThickenedAtTarget').split(
    'def repairedSphereAtWithThickenedCornersProperty',1)[1].split(
    '\n\ndef originalWhitneyThickenedAtTarget',1)[0]
assert new_at == old_at.replace(
    'matchedCircleWithCornersForPairProperty','matchedCircleWithBothThickeningsForPairProperty')
old_selected = (old / 'OriginalSignedCornerFamilyTarget.lean').read_text().split(
    'def selectedSignedCornerSphereProperty',1)[1].split('\nend Poincare4D.',1)[0]
new_selected = source('OriginalWhitneyThickenedSelectedTarget').split(
    'def selectedThickenedCornerSphereProperty',1)[1].split('\nend Poincare4D.',1)[0]
assert new_selected == old_selected.replace(
    'repairedSphereAtWithSignedCornersProperty','repairedSphereAtWithThickenedCornersProperty').replace(
    'selectedSignedCornerSphereProperty','selectedThickenedCornerSphereProperty').replace(
    'protectedSignedCornerSphereFamilyProperty','protectedThickenedCornerSphereFamilyProperty')
old_ready = (old / 'OriginalSignedWhitneyCornersTarget.lean').read_text().split(
    'def NormalizedRealizedWithSignedCornerLedger',1)[1].split(
    'def originalSignedCornerFromWitnessTarget',1)[0]
new_ready = source('OriginalWhitneyThickenedFamilyTarget').split(
    'def NormalizedRealizedWithThickenedCornerLedger',1)[1].split(
    'def originalWhitneyThickenedFromWitnessTarget',1)[0]
assert new_ready == old_ready.replace(
    'OriginalSignedCornerReady','OriginalWhitneyThickenedReady').replace(
    'NormalizedRealizedWithSignedCornerLedger','NormalizedRealizedWithThickenedCornerLedger').replace(
    'protectedSignedCornerSphereFamilyProperty','protectedThickenedCornerSphereFamilyProperty')
inline = source('OriginalWhitneyThickenedFamilyMain').split(
    'theorem actual_original_whitney_thickened_family_literal :\n',1)[1].split(
    ' :=\n  originalWhitneyThickenedPair_contract_iff.mp',1)[0]
literal = source('OriginalWhitneyThickenedFamilyLiteral').split(
    'def originalWhitneyThickenedPairLiteralTarget : Prop :=\n',1)[1].split(
    '\n\ntheorem originalWhitneyThickenedPair_contract_iff',1)[0].rstrip()
assert inline == literal
gate_log = Path(accepted[gate_module]['log']).read_text()
summary, = re.findall(r'^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]$', gate_log, re.M)
owned, private, generated, closure, suppliers, exact, literals = map(int, summary)
assert (suppliers, exact, literals) == (16, 5, 1)
assert len(re.findall(r'^AUDIT ', gate_log, re.M)) == owned
assert len(re.findall(r'^SUPPLIED ', gate_log, re.M)) == exact
assert len(re.findall(r'^CONTRACT ', gate_log, re.M)) == literals
provider_rows = re.findall(r'^PROVIDER (\S+) (\S+)$', gate_log, re.M)
assert len(provider_rows) == suppliers == len(set(provider_rows))
providers = [{'module':m,'name':n,'object':str(first_object(m)),'sha256':digest(first_object(m))}
             for m,n in provider_rows]
result = dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_FULL_ORIGINAL_WHITNEY_THICKENED_FAMILY',
    author='/root/original_full_corner_plan',
    task=env['task_id'], at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=list(accepted.values()), accepted_mathematical_modules=len(expected)-1, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3,
    suppliers=providers, direct_imports=direct_imports, frozen_inputs=pins,
    parent_providers=parent_evidence,
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(r['exit_code'] != 0 for r in attempts),
    guard_hits=sum(bool(r['watchdog_reason']) for r in attempts),
    actual_original_signed_pair_two_thickenings_proved=True,
    exact_full_sheet_incidence_proved=True, full_T_hT_w_two_thickenings_assembled=True,
    framing_obstruction_zero_proved=False, original_theorem_complete=False)
output = root / 'VERIFICATION.json'
output.write_text(json.dumps(result,indent=2)+'\n')
print('PASS',len(accepted),'modules; closure',closure,'VERIFICATION',digest(output))
