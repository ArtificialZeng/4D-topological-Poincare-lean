#!/usr/bin/env python3
"""Bind the exact punctured corrected lens and literal original rim gluing parameters."""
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
parent_env = Path(env['parent_environment'])
parent = read(parent_env)
paths = [Path(p) for p in env['LEAN_PATH'].split(':')]
parent_paths = [Path(p) for p in parent['LEAN_PATH'].split(':')]
lean_lib = Path(env['lean']).parent.parent / 'lib/lean'
added = [Path(p) for p in env['extra_provider_paths']]
supplemental = [Path(p) for p in env['supplemental_parent_paths']]
inherited = list(dict.fromkeys([*added, *parent_paths, *supplemental]))
assert paths == [root / 'objects', *inherited]
assert parent_env.parent.parent == base / 'research/git_codex/actual_native_whitney_added_mixed_cell_family'
assert digest(parent_env) == read(parent_env.parent.parent / 'build/NativeWhitneyAddedMixedCellFamilyCore-004.json')['environment_sha256']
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
for module in ('NativeWhitneyAddedMixedCellFamilyCore','NativeWhitneyAddedClosedMixedCellCore'):
    obj = first_object(module)
    provider_v = read(obj.parent.parent / 'VERIFICATION.json')
    assert provider_v['standard_axioms'] == std3 and provider_v['original_theorem_complete'] is False
    provider, = (r for r in provider_v['accepted'] if r['module'] == module)
    assert obj == Path(provider.get('first_object', provider.get('object'))) and digest(obj) == provider['object_sha256']
    assert digest(provider['source']) == provider['source_sha256']
    assert digest(provider['receipt']) == provider['receipt_sha256']
    path = Path(provider['source']).relative_to(base).as_posix()
    assert subprocess.check_output(['git','-C',str(integration),'show','HEAD:'+path]) == Path(provider['source']).read_bytes()
    verified_dependencies[module] = dict(source=provider['source'], source_sha256=provider['source_sha256'],
        receipt=provider['receipt'], receipt_sha256=provider['receipt_sha256'], object=str(obj), object_sha256=digest(obj))

legacy = base / 'research/git_codex/actual_original_finite_mixed_plumbing'
legacy_gate = read(legacy / 'VERIFICATION.json')
for module in ('MixedCellGeometry',):
    row, = (r for r in legacy_gate['final_modules'] if r['module'] == module)
    rec = legacy / row['receipt']
    receipt = read(rec)
    source = legacy / 'source' / (module + '.lean')
    obj = first_object(module)
    assert receipt['exit_code'] == row['exit_code'] == 0 and row['warnings'] == 0
    assert digest(source) == digest(receipt['source_snapshot']) == row['source_sha256'] == receipt['source_sha256']
    assert obj == Path(receipt['olean_path']) and digest(obj) == receipt['olean_sha256']
    path = source.relative_to(base).as_posix()
    assert subprocess.check_output(['git','-C',str(integration),'show','HEAD:'+path]) == source.read_bytes()
    verified_dependencies[module] = dict(source=str(source), source_sha256=digest(source),
        receipt=str(rec), receipt_sha256=digest(rec), object=str(obj), object_sha256=digest(obj))

gate_module = 'AuditNativeWhitneyPuncturedCorrectedLens'
expected = {gate_module, 'NativeWhitneyPuncturedCorrectedLensCore',
            'NativeWhitneyPuncturedCorrectedLensTarget', 'NativeWhitneyPuncturedCorrectedLensLiteral'}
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
    assert row['environment_sha256_after'] == row['environment_sha256']
    assert digest(row['source_snapshot']) == row['source_sha256'] == row['source_snapshot_sha256']
    assert digest(row['log_path']) == row['log_sha256']
    log = Path(row['log_path']).read_text()
    row.update(receipt=str(receipt_path), receipt_sha256=digest(receipt_path), source=str(src),
               log=row['log_path'], warnings=len(re.findall(r'\bwarning:', log)))
    attempts.append(row)
    if row['exit_code'] == 0 and row['source_sha256'] == digest(src):
        assert row['environment_sha256'] == digest(config_path)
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
               for p in [*inherited, lean_lib])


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
            assert obj == first_object(name, inherited)
        direct_imports[m][name] = {'first_object': str(obj), 'sha256': digest(obj)}
    stripped = re.sub(r'/-.*?-/', '', code, flags=re.S)
    stripped = re.sub(r'--[^\n]*|#print axioms[^\n]*|"[^"]*"', '', stripped)
    assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', stripped), m

task = read(integration / 'coord/lead/tasks' / env['task_id'] / 'task.json')
pins = {}
proof = accepted['NativeWhitneyPuncturedCorrectedLensCore']
for mod in ('NativeWhitneyPuncturedCorrectedLensTarget','NativeWhitneyPuncturedCorrectedLensLiteral'):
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
result = dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_NATIVE_WHITNEY_PUNCTURED_CORRECTED_LENS', author='/root',
    task=env['task_id'], at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=list(accepted.values()), accepted_mathematical_modules=3, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3,
    suppliers=providers, direct_imports=direct_imports, verified_dependencies=verified_dependencies,
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(r['exit_code'] != 0 for r in attempts),
    guard_hits=sum(bool(r['watchdog_reason']) for r in attempts),
    same_actual_family_retained_and_exact_open_source_feet_deleted=True,
    compact_punctured_original_lens_retains_entire_frontier=True,
    exact_closed_cell_preimages_are_original_rims=True,
    exact_rim_chart_and_whole_original_sphere_avoidance=True,
    mixed_hit_global_removal_proved=False,
    det_proved=False,
    original_theorem_complete=False)
output = root / 'VERIFICATION.json'
output.write_text(json.dumps(result,indent=2)+'\n')
print('PASS',len(accepted),'modules; closure',closure,'VERIFICATION',digest(output))
