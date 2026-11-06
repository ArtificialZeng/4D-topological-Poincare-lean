#!/usr/bin/env python3
"""Bind the full original signed Whitney corner assembly and exact retained inputs."""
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

parent_v_path = Path(env['parent_verification']['path'])
parent_v = read(parent_v_path)
assert digest(parent_v_path) == env['parent_verification']['sha256']
assert parent_v['standard_axioms'] == std3
for parent_mod in ('RetainedSignedCornerPairCore', 'RetainedCornerPairCore'):
    row, = (p for p in parent_v['accepted'] if p['module'] == parent_mod)
    assert digest(row['source']) == row['source_sha256']
    assert digest(row['receipt']) == row['receipt_sha256']
    assert digest(first_object(parent_mod)) == row['object_sha256']

gate_module = 'AuditOriginalSignedWhitneyCorners'
expected = {
    'OriginalSignedCornerAtTarget','OriginalSignedCornerAtLiteral','OriginalSignedCornerAtCore',
    'OriginalSignedCornerFamilyTarget','OriginalSignedCornerFamilyAdapter','OriginalSignedCornerFamilyForget',
    'OriginalSignedWhitneyCornersTarget','OriginalSignedCornerLiteral','OriginalSignedCornerNormalization',
    'OriginalSignedCornerCore','OriginalSignedCornerMain',gate_module,
}
assert {p.stem for p in (root / 'source').glob('*.lean')} == expected
attempts = []
accepted = {}
for receipt_path in sorted((root / 'build').glob('*.json')):
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-\d{3,}\.json', receipt_path.name):
        continue
    row = read(receipt_path)
    m = row['module']
    historical_name = 'OriginalSignedCornerTarget'
    assert m in expected or m == historical_name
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
    if m in expected and row['exit_code'] == 0 and row['source_sha256'] == digest(src):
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
keys = (
    ('raw_freeze_commit', 'raw_source_commit', ('OriginalSignedCornerAtTarget','OriginalSignedCornerAtLiteral')),
    ('family_raw_proof', 'family_raw_source', ('OriginalSignedCornerFamilyTarget',)),
    ('renamed_raw_proof', 'renamed_raw_source', ('OriginalSignedWhitneyCornersTarget','OriginalSignedCornerLiteral')),
)
pins = {}
for proof_key, source_key, names in keys:
    for mod in names:
        path = Path(accepted[mod]['source'])
        relative = str(path.relative_to(base))
        pins[mod] = {'proof':task[proof_key], 'source':task[source_key]}
        for repo, commit in ((base, task[proof_key]), (integration, task[source_key])):
            archived = subprocess.check_output(['git','-C',str(repo),'show',commit+':'+relative])
            assert archived == path.read_bytes()

old = root.parent / 'actual_original_matched_whitney_circle/source'
def renamed(text):
    return text.replace('ActualOriginalMatchedWhitneyCircle','ActualOriginalSignedWhitneyCorners').replace(
        'selectedMatchedCircleSphereProperty','selectedSignedCornerSphereProperty').replace(
        'protectedMatchedCircleSphereFamilyProperty','protectedSignedCornerSphereFamilyProperty').replace(
        'repairedSphereAtWithMatchedCirclesProperty','repairedSphereAtWithSignedCornersProperty').replace(
        'NormalizedRealizedWithMatchedCircleLedger','NormalizedRealizedWithSignedCornerLedger').replace(
        'OriginalMatchedCircleReady','OriginalSignedCornerReady')
assert source('OriginalSignedCornerFamilyTarget') == renamed(
    (old/'OriginalMatchedCircleFamilyTarget.lean').read_text()).replace(
        'import MatchedAtFromCleanTarget','import OriginalSignedCornerAtTarget')
old_target=(old/'OriginalMatchedCircleTarget.lean').read_text()
new_target=source('OriginalSignedWhitneyCornersTarget')
a=old_target.split('def NormalizedRealizedWithMatchedCircleLedger',1)[1].split('def originalMatchedCircleFromWitnessTarget',1)[0]
b=new_target.split('def NormalizedRealizedWithSignedCornerLedger',1)[1].split('def originalSignedCornerFromWitnessTarget',1)[0]
assert b == renamed(a).replace('open ActualOriginalGlobalResidualLedger','open ActualOriginalGlobalResidualLedger\nopen ActualOriginalMatchedWhitneyCircle (OriginalMatchedCircleReady originalMatchedCirclePairTarget)')
old_at=(old/'MatchedAtFromCleanTarget.lean').read_text().split('def repairedSphereAtWithMatchedCirclesProperty',1)[1].split('\n\ndef matchedAtFromCleanTarget',1)[0]
new_at=source('OriginalSignedCornerAtTarget').split('def repairedSphereAtWithSignedCornersProperty',1)[1].split('\n\ndef originalSignedCornerAtTarget',1)[0]
clause=old_at.index('            ∀ L :')
assert new_at.startswith(old_at[:clause]+'            ('+old_at[clause:].lstrip()+') ∧\n')
assert "matchedCircleWithCornersForPairProperty S' g R E'" in new_at
literal=source('OriginalSignedCornerLiteral').split('def originalSignedCornerPairLiteralTarget : Prop :=\n',1)[1].split('\n\ntheorem originalSignedCornerPair_contract_iff',1)[0].rstrip()
inline=source('OriginalSignedCornerMain').split('theorem actual_original_signed_whitney_corners_literal :\n',1)[1].split(' :=\n  originalSignedCornerPair_contract_iff.mp',1)[0]
assert inline == literal
gate_log = Path(accepted[gate_module]['log']).read_text()
summary, = re.findall(r'^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]$', gate_log, re.M)
owned, private, generated, closure, suppliers, exact, literals = map(int, summary)
assert (suppliers, exact, literals) == (16, 5, 2)
assert len(re.findall(r'^AUDIT ', gate_log, re.M)) == owned
assert len(re.findall(r'^SUPPLIED ', gate_log, re.M)) == exact
assert len(re.findall(r'^CONTRACT ', gate_log, re.M)) == literals
provider_rows = re.findall(r'^PROVIDER (\S+) (\S+)$', gate_log, re.M)
assert len(provider_rows) == suppliers == len(set(provider_rows))
providers = [{'module':m,'name':n,'object':str(first_object(m)),'sha256':digest(first_object(m))}
             for m,n in provider_rows]
result = dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_FULL_ORIGINAL_SIGNED_WHITNEY_CORNERS',
    task=env['task_id'], at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=list(accepted.values()), accepted_mathematical_modules=11, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3,
    suppliers=providers, direct_imports=direct_imports, frozen_inputs=pins,
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(r['exit_code'] != 0 for r in attempts),
    guard_hits=sum(bool(r['watchdog_reason']) for r in attempts),
    same_circle_and_both_native_corners_from_retained_sign_laws=True,
    original_full_signed_pair_family_supplied=True, actual_original_corner_chart_assembled=False,
    framing_obstruction_zero_proved=False, original_theorem_complete=False)
output = root / 'VERIFICATION.json'
output.write_text(json.dumps(result,indent=2)+'\n')
print('PASS',len(accepted),'modules; closure',closure,'VERIFICATION',digest(output))
