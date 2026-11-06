#!/usr/bin/env python3
"""Bind the actual native whole piping arc tube in the original ambient manifold."""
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
added = list(map(Path, env['added_dependency_paths']))
assert paths == list(dict.fromkeys([root / 'objects', *parent_paths, *added]))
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

# Bind the inherited modules to their actual successful source receipts. The
# older suppliers keep their original receipt formats and resource records.
native = base / 'research/git_codex/actual_native_interior_working_region_next_spec'
native_bindings = read(native / 'CURRENT_PROOF_BINDINGS.json')
verified_dependencies = {}

def bind_dependency(module, source, receipt_path, expected_receipt_hash=None):
    row = read(receipt_path)
    obj = first_object(module)
    log = Path(row['log_path'])
    assert row['module'] == module and row['exit_code'] == 0 and not row.get('watchdog_reason')
    assert digest(source) == row['source_sha256'] == row['source_sha256_after']
    assert Path(row['olean_path']) == obj and digest(obj) == row['olean_sha256']
    assert digest(log) == row['log_sha256']
    if row.get('source_snapshot'):
        assert digest(row['source_snapshot']) == row['source_sha256']
    if expected_receipt_hash:
        assert digest(receipt_path) == expected_receipt_hash
    verified_dependencies[module] = dict(source=str(source), source_sha256=digest(source),
        receipt=str(receipt_path), receipt_sha256=digest(receipt_path), object=str(obj),
        object_sha256=digest(obj), log=str(log), log_sha256=digest(log))

native_modules = {'NativeFiniteWorkingCore','NativeWorkingMapSmooth',
                  'NativeCompactDiskWorkingCore','NativeInteriorWorkingCore'}
for binding in native_bindings:
    module = binding['module']
    if module in native_modules:
        bind_dependency(module, native / binding['source'], native / binding['receipt'],
                        binding['receipt_sha256'])
        assert verified_dependencies[module]['object_sha256'] == binding['object_sha256']
assert set(verified_dependencies) == native_modules
old_tube = base.parent / 'codex/research/git_codex/regular_embedded_arc_tube'
bind_dependency('WholeRegularArcTube', old_tube / 'WholeRegularArcTube.lean',
                old_tube / 'build/WholeRegularArcTube-003.json')
old_isolation = base.parent / 'codex-2/research/git_codex/actual_original_disk_isolation'
bind_dependency('ExteriorIsolation', old_isolation / 'source/ExteriorIsolation.lean',
                old_isolation / 'build/ExteriorIsolation-004.json')
avoid = root.parent / 'actual_native_whitney_piping_cell_avoidance'
avoid_binding, = (r for r in read(avoid / 'VERIFICATION.json')['accepted']
                  if r['module'] == 'NativeWhitneyPipingCellAvoidanceTarget')
bind_dependency(avoid_binding['module'], Path(avoid_binding['source']),
                Path(avoid_binding['receipt']), avoid_binding['receipt_sha256'])

gate_module = 'AuditNativeWhitneyPipingWholeArcTube'
expected = {gate_module, 'NativeWhitneyPipingWholeArcTubeCore',
            'NativeWhitneyPipingWholeArcTubeTarget', 'NativeWhitneyPipingWholeArcTubeLiteral'}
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

task = read(integration / 'coord/lead/tasks' / env['task_id'] / 'task.json')
pins = {}
proof = accepted['NativeWhitneyPipingWholeArcTubeCore']
assert proof['finished_at'] <= accepted[gate_module]['started_at']
for mod in ('NativeWhitneyPipingWholeArcTubeTarget','NativeWhitneyPipingWholeArcTubeLiteral'):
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
assert (suppliers, exact, literals) == (12, 2, 2)
assert len(re.findall(r'^AUDIT ', gate_log, re.M)) == owned
assert len(re.findall(r'^SUPPLIED ', gate_log, re.M)) == exact
provider_rows = re.findall(r'^PROVIDER (\S+) (\S+)$', gate_log, re.M)
assert len(provider_rows) == suppliers == len(set(provider_rows))
providers = [{'module':m,'name':n,'object':str(first_object(m)),'sha256':digest(first_object(m))}
             for m,n in provider_rows]
result = dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_NATIVE_WHITNEY_PIPING_WHOLE_ARC_TUBE', author='/root/corner_germs',
    task=env['task_id'], at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=list(accepted.values()), accepted_mathematical_modules=3, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3,
    suppliers=providers, direct_imports=direct_imports, verified_dependencies=verified_dependencies,
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(r['exit_code'] != 0 for r in attempts),
    guard_hits=sum(bool(r['watchdog_reason']) for r in attempts),
    same_actual_physical_arc_and_both_open_endpoint_axis_germs=True,
    actual_finite_interior_working_region_no_global_countability_or_boundaryless_premise=True,
    genuine_ambient_partial_diffeomorphism_with_uniform_closed_tube=True,
    compact_original_added_cell_union_avoided=True,
    endpoint_adapted_chart_compatibility_proved=False,
    original_theorem_complete=False)
output = root / 'VERIFICATION.json'
output.write_text(json.dumps(result,indent=2)+'\n')
print('PASS',len(accepted),'modules; closure',closure,'VERIFICATION',digest(output))
