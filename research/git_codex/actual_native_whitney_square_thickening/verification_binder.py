#!/usr/bin/env python3
"""Bind the actual ambient thickening of the same local Whitney square."""
import datetime
import hashlib
import json
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parent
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
appended = [Path(p) for p in env['explicit_after_parent_paths']]
assert paths == [root / 'objects', root / 'source', *parent_paths, *appended]
assert env['entire_parent_preserved'] and env['absent_module_preflight']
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
for parent_mod in ('NativeWhitneyArcSquareCore',):
    row, = (p for p in parent_v['accepted'] if p['module'] == parent_mod)
    assert digest(row['source']) == row['source_sha256']
    assert digest(row['receipt']) == row['receipt_sha256']
    assert digest(first_object(parent_mod)) == row['object_sha256']

supplier = env['appended_existing_supplier']
module = supplier['module']
assert module == 'MixedCornerThickening' and supplier['absent_from_parent']
for kind in ('object', 'source', 'verification', 'receipt'):
    assert digest(supplier[kind]['path']) == supplier[kind]['sha256']
assert first_object(module) == Path(supplier['object']['path'])
assert all(not (p / (module + ext)).exists()
           for p in [*parent_paths, lean_lib] for ext in ('.olean', '.lean'))
legacy_v = read(supplier['verification']['path'])
legacy_r = read(supplier['receipt']['path'])
assert legacy_v['all_owned_audit']['exit_code'] == legacy_r['exit_code'] == 0
assert legacy_v['all_owned_audit']['allowed_transitive_axioms'] == std3
assert legacy_r['source_stable'] and legacy_r['source_sha256'] == legacy_r['source_sha256_after'] == supplier['source']['sha256']
assert digest(legacy_r['log_path']) == legacy_r['log_sha256']
legacy_entry, = [row for row in legacy_v['final_evidence'] if row['module'] == module]
for kind in ('object', 'source', 'receipt'):
    assert legacy_entry[kind + '_path'] == supplier[kind]['path']
    assert legacy_entry[kind + '_sha256'] == supplier[kind]['sha256']
supplier_source = Path(supplier['source']['path']).read_text()
assert set(re.findall(r'^import ([A-Za-z0-9_.]+)$', supplier_source, re.M)) == set(supplier['unchanged_direct_import_providers'])
for dependency, binding in supplier['unchanged_direct_import_providers'].items():
    obj = first_object(dependency)
    assert obj == first_object(dependency, parent_paths) == Path(binding['path'])
    assert digest(obj) == binding['sha256']

gate_module = 'AuditNativeWhitneySquareThickening'
groups = ('NativeWhitneySquareThickening',)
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
        if name == module:
            assert obj == Path(supplier['object']['path'])
        elif name not in expected:
            assert obj == first_object(name, parent_paths)
        direct_imports[m][name] = {'first_object': str(obj), 'sha256': digest(obj)}
    stripped = re.sub(r'/-.*?-/', '', code, flags=re.S)
    stripped = re.sub(r'--[^\n]*|#print axioms[^\n]*|"[^"]*"', '', stripped)
    assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', stripped), m

proof = accepted['NativeWhitneySquareThickeningCore']
for mod in ('NativeWhitneySquareThickeningTarget', 'NativeWhitneySquareThickeningLiteral'):
    assert accepted[mod]['finished_at'] <= proof['started_at']
gate_log = Path(accepted[gate_module]['log']).read_text()
summary, = re.findall(r'^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]$', gate_log, re.M)
owned, private, generated, closure, suppliers, exact, literals = map(int, summary)
assert (suppliers, exact, literals) == (4, 1, 1)
assert len(re.findall(r'^AUDIT ', gate_log, re.M)) == owned
assert len(re.findall(r'^SUPPLIED ', gate_log, re.M)) == exact
provider_rows = re.findall(r'^PROVIDER (\S+) (\S+)$', gate_log, re.M)
assert len(provider_rows) == suppliers == len(set(provider_rows))
providers = [{'module':m,'name':n,'object':str(first_object(m)),'sha256':digest(first_object(m))}
             for m,n in provider_rows]
interrupted = [dict(path=str(p), sha256=digest(p))
               for p in sorted((root / 'build/interrupted').glob('*'))]
assert len(interrupted) == 2
result = dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_NATIVE_WHITNEY_SQUARE_THICKENING',
    initial_author='/root/native_chart_math_plan', author='/root/square_thickening_recovery',
    task=env['task_id'], at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted=list(accepted.values()), accepted_mathematical_modules=3, accepted_gate_modules=1,
    owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3,
    suppliers=providers, direct_imports=direct_imports,
    attempts_preserved=attempts, interrupted_attempt_artifacts=interrupted,
    interrupted_attempt_terminal_status='no terminal receipt after interruption',
    official_compiler_calls=len(attempts)+1,
    verified_external_supplier=supplier,
    inherited_supplier_warning_count=legacy_entry['warning_count'],
    failed_attempts=sum(r['exit_code'] != 0 for r in attempts),
    guard_hits=sum(bool(r['watchdog_reason']) for r in attempts),
    actual_local_ambient_thickening_proved=True,
    exact_same_zero_normal_slice_proved=True, original_two_corner_assembly_proved=False,
    global_thickening_proved=False, prescribed_whitney_frame_proved=False,
    framing_obstruction_zero_proved=False, original_theorem_complete=False)
output = root / 'VERIFICATION.json'
output.write_text(json.dumps(result,indent=2)+'\n')
print('PASS',len(accepted),'modules; closure',closure,'VERIFICATION',digest(output))
