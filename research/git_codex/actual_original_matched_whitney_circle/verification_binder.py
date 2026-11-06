#!/usr/bin/env python3
"""Bind the full original matched Whitney circle proof and its frozen inputs."""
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
assert parent_v['same_physical_whitney_circle_nullhomotopy_from_actual_retained_equal_labels_proved']
assert parent_v['standard_axioms'] == std3
parent_circle, = (p for p in parent_v['accepted'] if p['module'] == 'MatchedSheetWhitneyCircleCore')
assert digest(parent_circle['source']) == parent_circle['source_sha256']
assert digest(parent_circle['receipt']) == parent_circle['receipt_sha256']
assert digest(first_object('MatchedSheetWhitneyCircleCore')) == parent_circle['object_sha256']
for m, pin in read(root / 'environment/preflight.json')['first_providers'].items():
    assert first_object(m) == first_object(m, parent_paths) == Path(pin['path'])
    assert digest(pin['path']) == pin['sha256']

gate_module = 'AuditOriginalMatchedWhitneyCircle'
expected = {
    'MatchedCircleForPairProperty', 'MatchedAtFromCleanTarget', 'MatchedAtFromCleanLiteral',
    'MatchedAtFromCleanCore', 'OriginalMatchedCircleFamilyTarget', 'OriginalMatchedCircleFamilyAdapter',
    'OriginalMatchedCircleTarget', 'OriginalMatchedCircleLiteral', 'OriginalMatchedCircleNormalization',
    'OriginalMatchedCircleCore', 'OriginalMatchedCircleMain', gate_module,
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
        assert first_object(m) == obj and digest(obj) == row['olean_sha256']
        row.update(first_object=str(obj), object_sha256=row['olean_sha256'])
        accepted[m] = row
assert set(accepted) == expected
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

old = root.parent / 'actual_original_clean_boundary_arcs/source'
old_family = (old / 'OriginalCleanArcFamilyTarget.lean').read_text()
assert source('OriginalMatchedCircleFamilyTarget') == (old_family
    .replace('OriginalCleanArc', 'OriginalMatchedCircle')
    .replace('Poincare4D.ActualOriginalCleanBoundaryArcs', 'Poincare4D.ActualOriginalMatchedWhitneyCircle')
    .replace('selectedCleanArcSphereProperty', 'selectedMatchedCircleSphereProperty')
    .replace('protectedCleanArcSphereFamilyProperty', 'protectedMatchedCircleSphereFamilyProperty')
    .replace('repairedSphereAtWithCleanArcsProperty', 'repairedSphereAtWithMatchedCirclesProperty')
    .replace('import RepairedAtCleanTarget', 'import MatchedAtFromCleanTarget'))
old_at = (old / 'RepairedAtCleanTarget.lean').read_text().split('def repairedSphereAtWithCleanArcsProperty', 1)[1].split('\n\n/-- Extend', 1)[0]
new_at = source('MatchedAtFromCleanTarget').split('def repairedSphereAtWithMatchedCirclesProperty', 1)[1].split('\n\ndef matchedAtFromCleanTarget', 1)[0]
transport_at = old_at.index('            ∀ L :')
old_transport = old_at[transport_at:]
assert new_at.startswith(old_at[:transport_at] + '            (' + old_transport.lstrip() + ') ∧\n')
original_label_contract = old_transport.split("              ∀ i (p : Path qUnit (E' i).val.1)",1)[0]
assert new_at.endswith(original_label_contract + "              ∀ i j : Option (Sum J J), i ≠ j → L i = L j →\n                matchedCircleForPairProperty S' g R E' i j")

literal = source('OriginalMatchedCircleLiteral').split('def originalMatchedCirclePairLiteralTarget : Prop :=\n', 1)[1].split('\n\ntheorem originalMatchedCirclePair_contract_iff', 1)[0].rstrip()
inline = source('OriginalMatchedCircleMain').split('theorem actual_original_matched_whitney_circle_literal :\n', 1)[1].split(' :=\n  originalMatchedCirclePair_contract_iff.mp', 1)[0]
assert inline == literal

pins = {}
task_path = integration / 'coord/lead/tasks' / env['task_id'] / 'task.json'
task = read(task_path)
for step, names in [('at', ['MatchedCircleForPairProperty','MatchedAtFromCleanTarget','MatchedAtFromCleanLiteral']),
                    ('family', ['OriginalMatchedCircleFamilyTarget']),
                    ('original', ['OriginalMatchedCircleTarget','OriginalMatchedCircleLiteral'])]:
    for m in names:
        file = Path(accepted[m]['source'])
        relative = str(file.relative_to(base))
        pins[m] = {}
        for kind in ('proof','source'):
            commit = task['verified_steps'][step][kind]
            repo = base if kind == 'proof' else integration
            content = subprocess.check_output(['git','-C',str(repo),'show',commit + ':' + relative])
            assert content == file.read_bytes()
            pins[m][kind] = commit

gate_log = Path(accepted[gate_module]['log']).read_text()
summary, = re.findall(r'^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]$', gate_log, re.M)
owned, private, generated, closure, suppliers, exact, literals = map(int, summary)
assert (suppliers, exact, literals) == (20, 6, 3)
assert len(re.findall(r'^AUDIT ',gate_log,re.M)) == owned
assert len(re.findall(r'^SUPPLIED ',gate_log,re.M)) == exact
assert len(re.findall(r'^CONTRACT ',gate_log,re.M)) == literals
assert 'ACTUAL_ORIGINAL_MATCHED_WHITNEY_CIRCLES_SAME_REPAIR_AND_RETAINED_LABELS' in gate_log
provider_rows = re.findall(r'^PROVIDER (\S+) (\S+)$',gate_log,re.M)
assert len(provider_rows) == suppliers == len(set(provider_rows))
providers = [{'module':m,'name':n,'object':str(first_object(m)),'sha256':digest(first_object(m))}
             for m,n in provider_rows]
output = dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_ORIGINAL_MATCHED_WHITNEY_CIRCLES',
    task=env['task_id'], at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=list(accepted.values()), accepted_mathematical_modules=11, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3,
    suppliers=providers, attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(a['exit_code']!=0 for a in attempts),
    guard_hits=sum(bool(a['watchdog_reason'] or a['timed_out']) for a in attempts),
    historical_warnings=sum(a['warnings'] for a in attempts),
    raw_freeze_commits=pins, exact_old_repair_and_family_retention_checked=True,
    inline_literal_matches=True, direct_imports=direct_imports,
    environment_sha256=digest(config_path), driver_sha256=digest(driver),
    parent_verification=dict(path=str(parent_v_path),sha256=digest(parent_v_path)),
    same_original_matched_whitney_circle_family_proved=True, original_theorem_complete=False,
    prescribed_Whitney_framing_zero_proved=False, independent_review_claimed=False)
out = root / 'VERIFICATION.json'
out.write_text(json.dumps(output, indent=2)+'\n')
print('PASS', len(accepted), 'modules; closure', closure, 'VERIFICATION', digest(out))
