#!/usr/bin/env python3
"""Bind the exact original punctured room, official compiler evidence, and used suppliers."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
codex = root.parents[2]
integration = codex.parent / 'integration'
stem = 'OriginalQtCapFingerPuncturedRoom'
target, literal, aux, core, main = (stem + suffix for suffix in ('Target', 'Literal', 'Aux', 'Core', 'Main'))
audit = 'Audit' + stem
modules = (target, literal, aux, core, main, audit)
task_id = 'CX-ORIGINAL-QT-CAP-FINGER-PUNCTURED-ROOM-20261107'
proof_pin = 'aad7442d55e528d9aa915cb98a460fefd280eb5a'
source_pin = 'db2502e320aae4ecd75c9129a85a48c0578ee654'
coord_pin = '8b8f34e29c65d74c15af62505930b588a13d2b98'
pause_pin = '4e6b3ef1b422cc9d97ff9124ebad482e5f1a6925'
resume_pin = 'f892031d35c654525aa28113e6be7668c55ddf32'
std3 = ['propext', 'Classical.choice', 'Quot.sound']
config = root / 'environment/environment.json'
driver = config.with_name('build.py')
env_sha = '258d639c7bf200f943a397c9eb3ff5482b520c3d55532935992443163f38d69f'
archive = config.parent / 'archive' / (env_sha + '.json')
parent_scope = root.parent / 'actual_original_qt_cap_finger_full_witness'
survivor_scope = root.parent / 'actual_native_cap_finger_survivor_room'


def read(path):
    return json.loads(Path(path).read_text())


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def git_blob(repo, commit, path):
    return subprocess.check_output(['git', '-C', str(repo), 'show', f'{commit}:{path}'])


def verify_git(path, *refs):
    relative = path.relative_to(codex)
    for repo, commit in refs:
        assert git_blob(repo, commit, relative) == path.read_bytes(), (relative, commit)


def paths_of(env):
    return tuple(Path(path) for path in env['LEAN_PATH'].split(':'))


def imports(source):
    return re.findall(r'^import ([A-Za-z0-9_.]+)$', source.read_text(), re.M)


def check_receipt(row):
    assert digest(row['source_snapshot']) == row['source_sha256'] == row['source_snapshot_sha256']
    assert row['source_sha256_after'] == row['source_sha256']
    assert digest(row['log_path']) == row['log_sha256']
    assert digest(row['environment_snapshot']) == row['environment_sha256'] == row['environment_sha256_after']


def check_success(row, source, obj):
    assert row['exit_code'] == row['raw_exit_code'] == 0
    assert row['watchdog_reason'] is None and not row['timed_out']
    assert digest(source) == row['source_sha256']
    assert obj == Path(row['olean_path']) and digest(obj) == row['olean_sha256']
    assert not re.search(r'\bwarning:|\berror:|sorryAx', Path(row['log_path']).read_text())


env = read(config)
assert env['task_id'] == task_id and Path(env['scope']) == root
assert digest(config) == digest(archive) == env_sha and config.read_bytes() == archive.read_bytes()
parent_cfg = parent_scope / 'environment/environment.json'
assert Path(env['parent_environment']['path']) == parent_cfg
assert digest(parent_cfg) == env['parent_environment']['sha256'] == '585a011f907c72a3c745c2d4d231cb290e2866bebcc1357fecee4a27f461f3cb'
parent = read(parent_cfg)
parent_paths = paths_of(parent)
appended = (survivor_scope / 'objects', survivor_scope / 'source')
paths = paths_of(env)
assert len(parent_paths) == 1714 and len(paths) == 1718
assert paths == (root / 'objects', root / 'source', *parent_paths, *appended)
assert tuple(map(Path, env['appended_supplier_paths'])) == appended and env['entire_parent_preserved']
for key in ('lean', 'watchdog', 'explicit_module_aliases', 'compatibility_overlay_sha256'):
    assert env[key] == parent[key]
assert digest(driver) == digest(parent_cfg.with_name('build.py'))
assert env['watchdog']['timeout_seconds'] == 240
assert env['watchdog']['rss_limit_bytes'] == 8589934592
assert env['watchdog']['refuse_unchanged_killed_attempt']
lean_lib = Path(env['lean']).parent.parent / 'lib/lean'


def first_object(module, search=paths):
    package = module.split('.')[0]
    provider = next(p for p in (*search, lean_lib)
                    if (p / package).is_dir() or (p / (package + '.olean')).is_file())
    obj = provider / (module.replace('.', '/') + '.olean')
    assert obj.is_file(), (module, obj)
    return obj


aliases = {}
for module in ('SmoothInverse', *env['explicit_module_aliases'], 'NativeProtectedPerturbationCompat'):
    obj = first_object(module)
    assert obj == first_object(module, parent_paths)
    if module in env['explicit_module_aliases']:
        record = env['explicit_module_aliases'][module]
        assert digest(obj) == record['sha256'] == digest(record['original_object'])
    aliases[module] = dict(object=str(obj), sha256=digest(obj))

bindings = {}
parent_verifications = {}
for scope, proof, source_pin_old, verification_sha, supply_modules in (
    (parent_scope, 'e58d596324cdbd6c11a39876dcebd22c9bded732',
     'f4d6983d38c1f343f02e5ba6fab44e76ba85608d',
     'cfe33da344ab6726fa8c47bfa72b1375baeb093bae217a8bfd8c221e3a94f6a9',
     ('OriginalQtCapFingerFullWitnessTarget', 'OriginalQtCapFingerFullWitnessCore')),
    (survivor_scope, '548e0051c3190e9944de2558bfe611d91853b84f',
     '2c2fe008b3e4c2b9716441c9bd52e72ecda05d90',
     'f102911a675c77eacf2a5d8eff4b9a318ee10e5e486c03fd493c9b5763212131',
     ('NativeCapFingerSurvivorRoomTarget', 'NativeCapFingerSurvivorRoomCore')),
):
    refs = ((codex, proof), (integration, source_pin_old))
    verification = scope / 'VERIFICATION.json'
    verify_git(verification, *refs)
    assert digest(verification) == verification_sha
    v = read(verification)
    assert v['standard_axioms'] == std3
    parent_verifications[scope.name] = dict(proof_commit=proof, source_commit=source_pin_old,
                                          verification_sha256=verification_sha)
    for module in supply_modules:
        old = next(item for item in v['accepted'] if item['module'] == module)
        source = Path(old['source'])
        receipt = Path(old['receipt'])
        row = read(receipt)
        obj = first_object(module)
        assert obj.parent == scope / 'objects' and digest(receipt) == old['receipt_sha256']
        check_receipt(row)
        check_success(row, source, obj)
        assert digest(obj) == old['object_sha256']
        environment = Path(row['environment_snapshot'])
        for path in (source, receipt, environment, Path(row['source_snapshot']), Path(row['log_path'])):
            verify_git(path, *refs)
        supplier_paths = paths_of(read(environment))
        assert first_object(module, supplier_paths) == obj
        for dependency in imports(source):
            assert first_object(dependency, supplier_paths) == first_object(dependency)
        bindings[module] = dict(source=str(source), source_sha256=digest(source),
            source_commit=source_pin_old, proof_commit=proof, object=str(obj), object_sha256=digest(obj),
            receipt=str(receipt), receipt_sha256=digest(receipt), environment_sha256=digest(environment),
            source_snapshot=row['source_snapshot'], log=row['log_path'])
verify_git(parent_cfg, (integration, parent_verifications[parent_scope.name]['source_commit']))

raw_refs = ((codex, proof_pin), (integration, source_pin))
for path in (config, archive, driver):
    verify_git(path, *raw_refs)
task_path = Path('coord/lead/tasks') / task_id / 'task.json'
task = json.loads(git_blob(integration, coord_pin, task_path))
assert task['raw_frozen'] and not task['producer_proved']
assert task['raw_freeze_commit'] == proof_pin and task['raw_source_commit'] == source_pin
assert {p.stem for p in (root / 'source').glob('*.lean')} == set(modules)

attempts = []
accepted = {}
for receipt in sorted((root / 'build').glob('*.json')):
    assert re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-\d{3,}\.json', receipt.name), receipt
    row = read(receipt)
    module = row['module']
    assert module in modules
    source = root / 'source' / (module + '.lean')
    obj = root / 'objects' / (module + '.olean')
    assert row['command'] == [env['lean'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000',
                              '--root=' + str(root / 'source'), str(source), '-o', str(obj)]
    assert row['cwd'] == str(root) and row['wrapper_sha256'] == digest(driver)
    assert row['environment_sha256'] == env_sha and Path(row['environment_snapshot']) == archive
    check_receipt(row)
    log = Path(row['log_path']).read_text()
    row.update(source=str(source), receipt=str(receipt), receipt_sha256=digest(receipt),
               log=row['log_path'], warnings=len(re.findall(r'\bwarning:', log)), accepted=False)
    if row['exit_code'] == 0 and row['source_sha256'] == digest(source) and row['warnings'] == 0:
        assert module not in accepted and first_object(module) == obj
        check_success(row, source, obj)
        row.update(first_object=str(obj), object_sha256=digest(obj), accepted=True)
        accepted[module] = row
    attempts.append(row)
assert set(accepted) == set(modules)
assert accepted[literal]['source_sha256'] == task['raw_source_sha256']
for module in (target, literal):
    row = accepted[module]
    for field in ('source', 'receipt', 'source_snapshot', 'log'):
        verify_git(Path(row[field]), *raw_refs)
for module in modules:
    row = accepted[module]
    verify_git(Path(row['source']), (codex, pause_pin))
    if module in (target, literal, aux, core):
        for field in ('receipt', 'source_snapshot', 'log'):
            verify_git(Path(row[field]), (codex, pause_pin))
for before, after in zip(modules, modules[1:]):
    assert accepted[before]['finished_at'] <= accepted[after]['started_at']
assert accepted[aux]['started_at'] >= task['last_checked_at']
resume_time = int(subprocess.check_output(['git', '-C', str(integration), 'show', '-s', '--format=%ct', resume_pin]))
assert datetime.fromisoformat(accepted[main]['started_at']).timestamp() >= resume_time

raw = 'originalQtCapFingerPuncturedRoomTarget'
old_raw = 'originalQtCapFingerFullWitnessTarget'
consumer = 'exact_raw_original_qt_cap_finger_punctured_room'
namespace = 'Poincare4D.ActualOriginalQtCapFingerPuncturedRoom.'
raw_body = Path(accepted[target]['source']).read_text().split(f'def {raw} : Prop :=\n')[1].split('\n\nend ')[0]
old_body = Path(bindings['OriginalQtCapFingerFullWitnessTarget']['source']).read_text().split(
    f'def {old_raw} : Prop :=\n')[1].split('\n\nend ')[0]
literal_body = Path(accepted[literal]['source']).read_text().split(f'{raw} ↔\n')[1].split(' := Iff.rfl')[0]
consumer_body = Path(accepted[main]['source']).read_text().split(f'theorem {consumer} :\n')[1].split(
    f' :=\n  {raw}_literal.mp')[0]
assert raw_body == literal_body == consumer_body
append_marker = " ∧\n                  let W := (g '' Pmove ∪ (G 1) '' Pmove)ᶜ"
assert raw_body.split(append_marker)[0] == old_body

for module in modules[:-1]:
    log = Path(accepted[module]['log']).read_text()
    axiom_strings = re.findall(r'depends on axioms: \[([^\]]*)\]', log)
    assert len(axiom_strings) == 1 and [s.strip() for s in axiom_strings[0].split(',')] == std3

direct_imports = {}
for module, row in accepted.items():
    assert all(not (p / (module + suffix)).is_file() for p in (*parent_paths, *appended, lean_lib)
               for suffix in ('.lean', '.olean'))
    source = Path(row['source'])
    direct_imports[module] = {}
    for dependency in imports(source):
        obj = first_object(dependency)
        if dependency not in modules:
            assert obj == first_object(dependency, (*parent_paths, *appended))
        direct_imports[module][dependency] = dict(first_object=str(obj), sha256=digest(obj))
    code = re.sub(r'/-.*?-/', '', source.read_text(), flags=re.S)
    code = re.sub(r'--[^\n]*|#print axioms[^\n]*|"[^"]*"', '', code)
    assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', code)

gate = Path(accepted[audit]['log']).read_text()
summary, = re.findall(
    r'^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]$',
    gate, re.M)
owned, private, generated, closure, suppliers, exact, literals = map(int, summary)
assert (suppliers, exact, literals) == (3, 1, 1) and closure > 0
assert len(re.findall(r'^AUDIT ', gate, re.M)) == owned
assert len(re.findall(r'^SUPPLIED ', gate, re.M)) == exact
assert len(re.findall(r'^EXACT_LITERAL_CONSUMER ', gate, re.M)) == literals
raw_name, proof_name, literal_name, consumer_name = (
    namespace + name for name in (raw, raw + '_holds', raw + '_literal', consumer))
assert f'SUPPLIED {proof_name} {raw_name} LITERAL {literal_name}' in gate.splitlines()
assert f'EXACT_LITERAL_CONSUMER {consumer_name} {proof_name} {literal_name}' in gate.splitlines()
aux_name = namespace + 'punctured_room_of_exact_finger_ledger'
parent_name = 'Poincare4D.ActualOriginalQtCapFingerFullWitness.originalQtCapFingerFullWitnessTarget_holds'
survivor_name = 'Poincare4D.ActualNativeCapFingerSurvivorRoom.nativeCapFingerSurvivorRoomTarget_holds'
expected = {aux_name: aux, parent_name: 'OriginalQtCapFingerFullWitnessCore',
            survivor_name: 'NativeCapFingerSurvivorRoomCore'}
provider_rows = re.findall(r'^PROVIDER (\S+) (\S+)$', gate, re.M)
assert len(provider_rows) == suppliers and {name: module for module, name in provider_rows} == expected
providers = []
for module, name in provider_rows:
    obj = first_object(module)
    binding = accepted[aux] if module == aux else bindings[module]
    assert digest(obj) == binding['object_sha256']
    providers.append(dict(module=module, name=name, object=str(obj), sha256=digest(obj)))
direct_reads = re.findall(r'^DIRECT (\S+) (\S+)$', gate, re.M)
assert len(direct_reads) == 3 and set(direct_reads) == {
    (proof_name, aux_name), (proof_name, parent_name), (aux_name, survivor_name)}

result = dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_ORIGINAL_QT_CAP_FINGER_PUNCTURED_ROOM',
    author='/root/native_pairs_gate', task=task_id, at=datetime.now(timezone.utc).isoformat(),
    accepted=[accepted[module] for module in modules], accepted_mathematical_modules=5,
    accepted_gate_modules=1, owned=owned, private=private, generated=generated, actual_closure=closure,
    exact_targets=exact, full_literals=literals, standard_axioms=std3, suppliers=providers,
    direct_proof_suppliers=direct_reads, direct_imports=direct_imports, first_object_aliases=aliases,
    bound_project_suppliers=bindings, inherited_supplier_evidence=parent_verifications,
    parent_environment=env['parent_environment'], proof_environment=dict(sha256=env_sha, paths=len(paths)),
    appended_paths=list(map(str, appended)), parent_body_preserved_bytes=len(old_body.encode()),
    exact_raw_pins=dict(proof=proof_pin, source=source_pin, coord=coord_pin),
    pause_snapshot_commit=pause_pin, explicit_resume_commit=resume_pin,
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(row['exit_code'] != 0 for row in attempts),
    warning_attempts=sum(row['warnings'] > 0 for row in attempts),
    guard_hits=sum(bool(row['watchdog_reason']) for row in attempts),
    same_complete_parent_witness_and_selected_data=True,
    whole_punctured_source_and_image_reads=True, full_terminal_fibres_and_all_time_germs=True,
    intermediate_moving_image_avoidance_proved=False, finite_repetition_proved=False,
    independent_recompile=False, original_theorem_complete=False)
output = root / 'VERIFICATION.json'
output.write_text(json.dumps(result, indent=2) + '\n')
print('PASS', len(accepted), 'modules; closure', closure, 'VERIFICATION', digest(output))
