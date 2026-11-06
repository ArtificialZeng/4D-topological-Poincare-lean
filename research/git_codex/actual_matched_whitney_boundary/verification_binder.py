#!/usr/bin/env python3
"""Bind the same physical Whitney circle nullity with its retained group labels."""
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
assert parent_v['actual_same_clean_arcs_native_interval_circle_consumer_proved']
assert parent_v['standard_axioms'] == std3
parent_pair, = (p for p in parent_v['accepted'] if p['module'] == 'ActualSheetWhitneyCircleCore')
assert digest(parent_pair['source']) == parent_pair['source_sha256']
assert digest(parent_pair['receipt']) == parent_pair['receipt_sha256']
assert digest(first_object('ActualSheetWhitneyCircleCore')) == parent_pair['object_sha256']

preflight = read(root / 'environment/preflight.json')
source_comparison = first_object('SimplyConnectedSourceComparison')
assert source_comparison == first_object('SimplyConnectedSourceComparison', parent_paths) == Path(preflight['first_provider'])
assert digest(source_comparison) == preflight['first_provider_sha256']
extra_preflight = read(root / 'environment/two_half_preflight.json')
assert digest(first_object('ResidualMarkedPhase')) == extra_preflight['provider_sha256']
assert str(first_object('ResidualMarkedPhase')) == extra_preflight['actual_loop_nullity_provider']
sheet_preflight = read(root / 'environment/matched_sheet_preflight.json')
assert digest(sheet_preflight['unchanged_arc_circle_contract']) == sheet_preflight['contract_sha256']

gate_module = 'AuditActualMatchedWhitneyBoundary'
expected = {a + b for a in ('MatchedWhitneyPaths', 'TwoHalfNullCircle', 'MatchedSheetWhitneyCircle')
            for b in ('Target', 'Literal', 'Core')} | {gate_module}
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

pins = {}
task_path = integration / 'coord/lead/tasks' / env['task_id'] / 'task.json'
task = read(task_path)
for prefix, names in [('raw', ['MatchedWhitneyPathsTarget','MatchedWhitneyPathsLiteral']),
                      ('two_half', ['TwoHalfNullCircleTarget','TwoHalfNullCircleLiteral']),
                      ('matched_sheet', ['MatchedSheetWhitneyCircleTarget','MatchedSheetWhitneyCircleLiteral'])]:
    for m in names:
        file = Path(accepted[m]['source'])
        relative = str(file.relative_to(base))
        pins[m] = {}
        for kind in ('proof','source'):
            commit = task[prefix + '_' + kind] if prefix == 'raw' else task['verified_steps'][prefix][kind]
            repo = base if kind == 'proof' else integration
            content = subprocess.check_output(['git','-C',str(repo),'show',commit + ':' + relative])
            assert content == file.read_bytes()
            pins[m][kind] = commit

gate_log = Path(accepted[gate_module]['log']).read_text()
summary, = re.findall(r'^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]$', gate_log, re.M)
owned, private, generated, closure, suppliers, exact, literals = map(int, summary)
assert (suppliers, exact, literals) == (8, 3, 3)
assert len(re.findall(r'^AUDIT ', gate_log, re.M)) == owned
assert len(re.findall(r'^SUPPLIED ', gate_log, re.M)) == exact
assert len(re.findall(r'^CONTRACT ', gate_log, re.M)) == literals
assert 'ACTUAL_RETAINED_EQUAL_LABELS_SAME_PHYSICAL_WHITNEY_CIRCLE_NULL' in gate_log
provider_rows = re.findall(r'^PROVIDER (\S+) (\S+)$', gate_log, re.M)
assert len(provider_rows) == suppliers == len(set(provider_rows))
providers = [{'module':m,'name':n,'object':str(first_object(m)),'sha256':digest(first_object(m))}
             for m,n in provider_rows]
output = dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_SAME_PHYSICAL_WHITNEY_CIRCLE_NULL',
    task=env['task_id'], at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=list(accepted.values()), accepted_mathematical_modules=9, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3,
    suppliers=providers, attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(a['exit_code']!=0 for a in attempts),
    guard_hits=sum(bool(a['watchdog_reason'] or a['timed_out']) for a in attempts),
    historical_warnings=sum(a['warnings'] for a in attempts),
    raw_freeze_commits=pins, direct_imports=direct_imports,
    environment_sha256=digest(config_path), driver_sha256=digest(driver),
    parent_verification=dict(path=str(parent_v_path),sha256=digest(parent_v_path)),
    same_physical_whitney_circle_nullhomotopy_from_actual_retained_equal_labels_proved=True,
    full_original_circle_assembly_proved=False, original_theorem_complete=False,
    prescribed_Whitney_framing_zero_proved=False, independent_review_claimed=False)
out = root / 'VERIFICATION.json'
out.write_text(json.dumps(output, indent=2)+'\n')
print('PASS', len(accepted), 'modules; closure', closure, 'VERIFICATION', digest(out))
