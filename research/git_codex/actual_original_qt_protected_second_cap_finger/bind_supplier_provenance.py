#!/usr/bin/env python3
"""Bind the actual second-finger sources, finite builds and used providers."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import re
import subprocess

root = Path(__file__).resolve().parent
codex = root.parents[2]
integration = codex.parent / 'integration'
stem = 'OriginalQtProtectedSecondCapFinger'
modules = tuple(stem + s for s in ('Target', 'Literal', 'Match', 'MoveNative', 'Preservation', 'Witness', 'Core', 'Main', 'Audit'))
task = 'CX-ORIGINAL-QT-PROTECTED-SECOND-CAP-FINGER-20261107'
freeze = 'c7b5914950be434567e76f0a3c180cbd40f66316'
source_freeze = '01fce62577e5b55b5d4ff6d4ff5983f2e1222ab7'
lease = '41b54a657de8f871018f2c5878d8fb5144cb10e7'
config = root / 'environment/environment.json'
driver = config.with_name('build.py')
config_sha = 'fdb3e65e95a66cadcc28175ac4ab77d6a1f9ebb997fdaedaa2eee470bcf55868'
std3 = ['propext', 'Classical.choice', 'Quot.sound']

def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def read(p):
    return json.loads(Path(p).read_text())

def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args])

def bind_git(path, repo, commit):
    assert git(repo, 'show', commit + ':' + str(path.relative_to(repo))) == path.read_bytes(), path

env = read(config)
parent_scope = root.parent / 'actual_original_qt_cap_finger_sphere_qt_window'
parent_config = parent_scope / 'environment/environment.json'
parent = read(parent_config)
assert env['task_id'] == env['task'] == task and Path(env['scope']) == root
assert digest(config) == config_sha
assert Path(env['parent_environment']['path']) == parent_config
assert digest(parent_config) == env['parent_environment']['sha256'] == '2024634b4adb4c746f1e9f1fff6de1fb4b24810676b2d0b169fc87b3d862b04a'
paths = tuple(map(Path, env['LEAN_PATH'].split(':')))
old_paths = tuple(map(Path, parent['LEAN_PATH'].split(':')))
assert len(paths) == 1728 and paths == (root / 'objects', root / 'source', *old_paths)
for key in ('lean', 'watchdog', 'explicit_module_aliases', 'compatibility_overlay_sha256'):
    assert env[key] == parent[key]
assert env['watchdog']['timeout_seconds'] == 240 and env['watchdog']['rss_limit_bytes'] == 8589934592
assert env['watchdog']['refuse_unchanged_killed_attempt']
assert digest(driver) == digest(parent_config.with_name('build.py'))
lean_lib = Path(env['lean']).parent.parent / 'lib/lean'

def first_object(module, search=paths):
    package = module.split('.')[0]
    provider = next(p for p in (*search, lean_lib) if (p / package).is_dir() or (p / (package + '.olean')).is_file())
    obj = provider / (module.replace('.', '/') + '.olean')
    assert obj.is_file(), (module, obj)
    return obj

aliases = {}
for module in ('SmoothInverse', *env['explicit_module_aliases'], 'NativeProtectedPerturbationCompat'):
    obj = first_object(module)
    assert obj == first_object(module, old_paths)
    if module in env['explicit_module_aliases']:
        record = env['explicit_module_aliases'][module]
        assert digest(obj) == record['sha256'] == digest(record['original_object'])
    aliases[module] = dict(object=str(obj), sha256=digest(obj))

for path in (config, driver, root / 'source' / (modules[0] + '.lean'), root / 'source' / (modules[1] + '.lean')):
    bind_git(path, codex, freeze)
    assert git(integration, 'show', source_freeze + ':' + str(path.relative_to(codex))) == path.read_bytes()
frozen_task = json.loads(git(integration, 'show', lease + ':coord/lead/tasks/' + task + '/task.json'))
assert frozen_task['raw_frozen'] and frozen_task['core_authorized']
freeze_time = int(git(codex, 'show', '-s', '--format=%ct', freeze))
assert {p.stem for p in (root / 'source').glob('*.lean')} == set(modules)

def bind_receipt(row):
    assert row['source_sha256'] == row['source_sha256_after'] == row['source_snapshot_sha256'] == digest(row['source_snapshot'])
    assert row['environment_sha256'] == row['environment_sha256_after'] == digest(row['environment_snapshot'])
    assert row['log_sha256'] == digest(row['log_path'])

def bind_success(row, source, obj):
    assert row['exit_code'] == row['raw_exit_code'] == 0 and not row.get('watchdog_reason') and not row.get('timed_out')
    assert row['source_sha256'] == digest(source)
    assert Path(row['olean_path']) == obj and row['olean_sha256'] == digest(obj)
    assert not re.search(r'\bwarning:|\berror:|sorryAx', Path(row['log_path']).read_text())

attempts, accepted = [], {}
for receipt in sorted((root / 'build').glob('*.json')):
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-\d{3,}\.json', receipt.name):
        continue
    row = read(receipt)
    mod = row['module']
    assert mod in modules
    src = root / 'source' / (mod + '.lean')
    obj = root / 'objects' / (mod + '.olean')
    assert row['command'] == [env['lean'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000', '--root=' + str(root / 'source'), str(src), '-o', str(obj)]
    assert row['cwd'] == str(root) and row['wrapper_sha256'] == digest(driver)
    assert row['environment_sha256'] == config_sha
    bind_receipt(row)
    if mod not in modules[:2]:
        assert datetime.fromisoformat(row['started_at']).timestamp() >= freeze_time
    log = Path(row['log_path']).read_text()
    row.update(source=str(src), receipt=str(receipt), receipt_sha256=digest(receipt), log=row['log_path'], warnings=len(re.findall(r'\bwarning:', log)), accepted=False)
    if row['exit_code'] == 0 and row['source_sha256'] == digest(src) and row['warnings'] == 0:
        assert mod not in accepted and first_object(mod) == obj
        bind_success(row, src, obj)
        row.update(first_object=str(obj), object_sha256=digest(obj), accepted=True)
        accepted[mod] = row
    attempts.append(row)
assert set(accepted) == set(modules)
assert accepted[modules[1]]['source_sha256'] == frozen_task['raw_source_sha256']

audit_log = Path(accepted[modules[-1]]['log_path']).read_text()
counts = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3', audit_log)
assert counts, 'Final audit counts absent'
owned, private, generated, closure, supplier_count, exact, literals = map(int, counts.groups())
assert exact == literals == 1
assert 'ONE_PARENT_INVOCATION' in audit_log
providers = re.findall(r'^PROVIDER (\S+) (\S+)$', audit_log, re.M)
direct = re.findall(r'^DIRECT (\S+) (\S+)$', audit_log, re.M)
assert len(providers) == supplier_count

# Only providers actually named by the final Lean audit are rebound here.
# The entire inherited library is not recompiled or rehashed.
source_pin = git(integration, 'rev-parse', 'HEAD').decode().strip()
bindings = []
for module, name in providers:
    obj = first_object(module)
    entry = dict(module=module, name=name, object=str(obj), sha256=digest(obj))
    if module not in modules:
        assert obj == first_object(module, old_paths)
        scope = obj.parent.parent
        src = scope / 'source' / (module + '.lean')
        if src.is_file():
            repo = next(p for p in src.parents if (p / '.git').exists())
            relative = src.relative_to(repo)
            assert git(integration, 'show', source_pin + ':' + str(relative)) == src.read_bytes()
            records = []
            for rp in sorted((scope / 'build').glob(module + '-*.json')):
                rr = read(rp)
                if rr.get('exit_code') == 0 and rr.get('source_sha256') == digest(src) and rr.get('olean_sha256') == digest(obj):
                    records.append((rp, rr))
            assert records, (module, 'no source-bound supplier receipt')
            rp, rr = records[-1]
            bind_receipt(rr)
            bind_success(rr, src, obj)
            for p in (rp, Path(rr['source_snapshot']), Path(rr['log_path']), Path(rr['environment_snapshot'])):
                assert git(integration, 'show', source_pin + ':' + str(p.relative_to(repo))) == p.read_bytes(), p
            entry.update(source=str(src), source_sha256=digest(src), source_commit=source_pin,
                         receipt=str(rp), receipt_sha256=digest(rp), environment_sha256=rr['environment_sha256'])
        else:
            entry['inherited_library_provider'] = True
    bindings.append(entry)

body_literal = (root / 'source' / (modules[1] + '.lean')).read_text().split('originalQtProtectedSecondCapFingerTarget ↔\n', 1)[1].split(' := Iff.rfl', 1)[0]
main_text = (root / 'source' / (modules[-2] + '.lean')).read_text()
assert body_literal in main_text
raw_review = read(root / 'RAW_REVIEW.json')
assert raw_review['status'] == 'PASS'
assert raw_review['target_sha256'] == accepted[modules[0]]['source_sha256']
assert raw_review['literal_sha256'] == accepted[modules[1]]['source_sha256']
parent_v = parent_scope / 'VERIFICATION.json'
assert digest(parent_v) == '3b584bca351d65b03a446cb8a61d374776a785b29ea6c427a62c9ee0662d3a49'
assert git(integration, 'show', '92ca03e575a4aac508fa8521eac28f82a09b51b7:' + str(parent_v.relative_to(codex))) == parent_v.read_bytes()
out = dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_ORIGINAL_SECOND_PROTECTED_CAP_FINGER',
           author='root desktop Codex; close Match/Core; corner Preservation; native Main/Audit', task=task,
           at=datetime.now(timezone.utc).isoformat(), accepted=[accepted[m] for m in modules],
           accepted_mathematical_modules=list(modules[:-2]), accepted_gate_modules=list(modules[-2:]),
           owned=owned, private=private, generated=generated, actual_closure=closure, exact_targets=exact,
           full_literals=literals, standard_axioms=std3, suppliers=bindings,
           direct_proof_consumptions=direct, parent_environment=env['parent_environment'],
           proof_environment=dict(path=str(config), sha256=config_sha, paths=len(paths)), first_object_aliases=aliases,
           exact_raw_pins=dict(proof=freeze, source=source_freeze, authorization=lease), raw_source_review=raw_review,
           inherited_parent_evidence=dict(source='92ca03e575a4aac508fa8521eac28f82a09b51b7', verification_sha256=digest(parent_v)),
           attempts_preserved=attempts, official_compiler_calls=len(attempts),
           failed_attempts=sum(r['exit_code'] != 0 for r in attempts), warning_attempts=sum(bool(r['warnings']) for r in attempts),
           guard_hits=sum(bool(r['watchdog_reason']) for r in attempts),
           same_A2_actual_matching_and_second_clearance=True, all_time_first_double_fibres_germs_native_signs=True,
           same_original_F_complete_terminal_witness=True, two_original_mixed_pairs_deleted=True,
           arbitrary_finite_iteration=False, old_whole_marked_closed_cell_protection=False,
           independent_recompile=False, original_theorem_complete=False)
(root / 'VERIFICATION.json').write_text(json.dumps(out, indent=2, ensure_ascii=False) + '\n')
print(json.dumps(dict(verification_sha256=digest(root / 'VERIFICATION.json'), modules=len(modules), owned=owned,
                     closure=closure, suppliers=supplier_count, calls=len(attempts)), indent=2))
