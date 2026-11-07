#!/usr/bin/env python3
"""Bind the exact original sphere/Qt window and its used compiler providers."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
codex = root.parents[2]
integration = codex.parent / 'integration'
stem = 'OriginalQtCapFingerSphereQtWindow'
target, literal, arc, transport, detour, core, main, audit = (
    stem + suffix for suffix in ('Target', 'Literal', 'ArcAux', 'Transport', 'Detour', 'Core', 'Main', 'Audit'))
modules = (target, literal, arc, transport, detour, core, main, audit)
task = 'CX-ORIGINAL-QT-CAP-FINGER-SPHERE-QT-WINDOW-20261107'
proof_pin = 'dc21f3c86a7b1d3bd36184c28db3045c292f4c01'
source_pin = 'fbfa127c497b222da835e74fed9824fbd55eaf18'
coord_pin = '3ab73d80e3aacb90834c93a358b25cd2c38bd4aa'
std3 = ['propext', 'Classical.choice', 'Quot.sound']
config = root / 'environment/environment.json'
driver = config.with_name('build.py')
config_sha = '2024634b4adb4c746f1e9f1fff6de1fb4b24810676b2d0b169fc87b3d862b04a'
config_snapshot = config.parent / 'archive' / (config_sha + '.json')


def read(path):
    return json.loads(Path(path).read_text())


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def git_blob(repo, commit, relative):
    return subprocess.check_output(['git', '-C', str(repo), 'show', f'{commit}:{relative}'])


def same_git(path, worktree, refs):
    for repo, pin in refs:
        assert git_blob(repo, pin, path.relative_to(worktree)) == path.read_bytes(), (path, pin)


def search_paths(data):
    return tuple(map(Path, data['LEAN_PATH'].split(':')))


def imports(path):
    return re.findall(r'^import ([A-Za-z0-9_.]+)$', Path(path).read_text(), re.M)


def bind_receipt(row):
    assert row['source_sha256'] == row['source_sha256_after'] == row['source_snapshot_sha256'] == digest(row['source_snapshot'])
    assert row['environment_sha256'] == row['environment_sha256_after'] == digest(row['environment_snapshot'])
    assert row['log_sha256'] == digest(row['log_path'])


def bind_success(row, source, obj):
    assert row['exit_code'] == row['raw_exit_code'] == 0 and not row['watchdog_reason'] and not row['timed_out']
    assert row['source_sha256'] == digest(source)
    assert Path(row['olean_path']) == obj and row['olean_sha256'] == digest(obj)
    assert not re.search(r'\bwarning:|\berror:|sorryAx', Path(row['log_path']).read_text())


env = read(config)
assert env['task_id'] == env['task'] == task and Path(env['scope']) == root
assert digest(config) == digest(config_snapshot) == config_sha and config.read_bytes() == config_snapshot.read_bytes()
parent_config = Path(env['parent_environment']['path'])
parent_scope = root.parent / 'actual_original_qt_cap_finger_current_matched_window'
assert parent_config == parent_scope / 'environment/environment.json'
assert digest(parent_config) == env['parent_environment']['sha256'] == '7cc9b1ce2909e98993518859d133e76a9589074f3286a496022aa8a5c4f77c2f'
parent = read(parent_config)
paths, parent_paths = search_paths(env), search_paths(parent)
assert len(paths) == 1726 and len(parent_paths) == 1724
assert paths == (root / 'objects', root / 'source', *parent_paths)
assert env['entire_parent_preserved'] and not env['appended_paths']
assert env['appended_supplier_paths'] == parent['appended_supplier_paths']
for key in ('lean', 'watchdog', 'explicit_module_aliases', 'compatibility_overlay_sha256'):
    assert env[key] == parent[key]
assert env['watchdog']['timeout_seconds'] == 240 and env['watchdog']['rss_limit_bytes'] == 8589934592
assert env['watchdog']['refuse_unchanged_killed_attempt'] and digest(driver) == digest(parent_config.with_name('build.py'))
lean_lib = Path(env['lean']).parent.parent / 'lib/lean'
raw_refs = ((codex, proof_pin), (integration, source_pin))
for path in (config, config_snapshot, driver):
    same_git(path, codex, raw_refs)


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

archived, bindings, verifications = {}, {}, {}
for scope_name, proof, integrated, supplied_modules in (
    ('actual_original_qt_cap_finger_current_matched_window', '9e1830f5f37f4f1de7a3f70953928ae1cfbcda3c',
     '444eb748f38ad7508db34e773c39775af8d5fa45', ('OriginalQtCapFingerCurrentMatchedWindowAmbientAux',)),
    ('actual_original_qt_cap_finger_fresh_arc', 'b516417667a3536da58d56cd667ae9698015e0e2',
     '745431f55fb5eacea50193691199663f20671be3', ('OriginalQtCapFingerFreshArcTarget',)),
    ('actual_original_qt_cap_finger_punctured_room', 'd55d4b156b604cc09d1332faf5e80a5372ffa8c6',
     '613e395f5ec3d9cb4a8641a70ea29557a4b3c54d', ('OriginalQtCapFingerPuncturedRoomCore',)),
    ('actual_native_whitney_piping_cell_avoidance', '7aae17543aa0ddffd35dff810cfb8311799af472',
     'a0c8080c675e1923db5dbeab7ddd842222339b84', ('NativeWhitneyPipingArcFiniteAvoidanceCore', 'NativeWhitneyPipingCellAvoidanceTarget')),
    ('actual_original_qt_protected_cap_finger', '6b795beaeba8bf8f32b376dec0119cc147d79ecb',
     'c2eef2bc41373bbaedbb59b479b1253481e0b001', ('OriginalQtProtectedCapFingerComplementary',)),
    ('actual_native_cap_finger_survivor_room', '548e0051c3190e9944de2558bfe611d91853b84f',
     '2c2fe008b3e4c2b9716441c9bd52e72ecda05d90', ('NativeCapFingerSurvivorRoomCore',)),
    ('actual_original_relative_lens_geometry', 'ec418d4f37db7631e00a0e1d2c8187d58a3d5618',
     'b8f5b2eb957de892b02a3e1b2c9b5a2fc1df09c0', ('OriginalRelativeLensGeometryCore',)),
    ('actual_native_piping_relative_arc_transport', '3691968b8b1f78ad474ecb5b25ca48f132259d25',
     '5796c1679027863eb0d2c0509ef667dde8805de7', ('NativePipingRelativeArcTransportCore',)),
):
    scope = root.parent / scope_name
    verification = scope / 'VERIFICATION.json'
    refs = ((codex, proof), (integration, integrated))
    same_git(verification, codex, refs)
    evidence = read(verification)
    assert evidence['standard_axioms'] == std3
    verifications[scope_name] = evidence
    archived[scope_name] = dict(proof_commit=proof, source_commit=integrated, verification_sha256=digest(verification))
    for module in supplied_modules:
        old = next(row for row in evidence['accepted'] if row['module'] == module)
        source, receipt = Path(old['source']), Path(old['receipt'])
        row = read(receipt)
        obj = first_object(module)
        assert obj == first_object(module, parent_paths) and digest(receipt) == old['receipt_sha256']
        bind_receipt(row)
        bind_success(row, source, obj)
        assert old['object_sha256'] == row['olean_sha256']
        for path in (source, receipt, Path(row['source_snapshot']), Path(row['log_path']), Path(row['environment_snapshot'])):
            same_git(path, codex, refs)
        bindings[module] = dict(source=str(source), source_sha256=digest(source), object=str(obj),
            object_sha256=digest(obj), receipt=str(receipt), receipt_sha256=digest(receipt),
            environment_sha256=row['environment_sha256'], source_snapshot=row['source_snapshot'],
            log=row['log_path'], proof_commit=proof, source_commit=integrated)
same_git(parent_config, codex, ((integration, archived[parent_scope.name]['source_commit']),))

fresh_evidence = verifications['actual_original_qt_cap_finger_fresh_arc']
fresh_providers = {row['module']: row for row in fresh_evidence['suppliers']}
for module, worktree_name, pin, attempt in (
    ('ExteriorIsolation', 'codex-2', '8fe168e81f540c808199a339d1a1b7f5e31d6eed', 4),
    ('LensBoundaryFacts', 'codex-4', '0e0bac38f094e9fb6c9969e0736e568d6ae13e98', 3),
):
    worktree = codex.parent / worktree_name
    obj = first_object(module)
    assert obj == first_object(module, parent_paths)
    scope = obj.parents[1]
    source = scope / 'source' / (module + '.lean')
    receipt = scope / 'build' / f'{module}-{attempt:03}.json'
    row = read(receipt)
    bind_receipt(row)
    bind_success(row, source, obj)
    for path in (source, receipt, Path(row['source_snapshot']), Path(row['log_path']), Path(row['environment_snapshot'])):
        same_git(path, worktree, ((worktree, pin),))
    assert str(obj) == fresh_providers[module]['object'] and digest(obj) == fresh_providers[module]['sha256']
    bindings[module] = dict(source=str(source), source_sha256=digest(source), object=str(obj),
        object_sha256=digest(obj), receipt=str(receipt), receipt_sha256=digest(receipt),
        environment_sha256=row['environment_sha256'], source_snapshot=row['source_snapshot'],
        log=row['log_path'], proof_commit=pin, source_repository=str(worktree))
lib = fresh_evidence['bound_interiority_library_provider']
lib_module = 'Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary'
lib_source = Path(lib['source'])
lib_repo = next(p for p in lib_source.parents if p.name == 'mathlib')
assert git_blob(lib_repo, lib['source_commit'], lib_source.relative_to(lib_repo)) == lib_source.read_bytes()
assert digest(lib_source) == lib['source_sha256']
assert first_object(lib_module) == first_object(lib_module, parent_paths) == Path(lib['object'])
assert digest(lib['object']) == lib['object_sha256']

raw = 'originalQtCapFingerSphereQtWindowTarget'
consumer = 'exact_raw_original_qt_cap_finger_sphere_qt_window'
namespace = 'Poincare4D.ActualOriginalQtCapFingerSphereQtWindow.'
source_text = {module: (root / 'source' / (module + '.lean')).read_text() for module in modules}
start = '  ∀ (T : LevelTree)'
end = '\n\nend Poincare4D.'
old_text = Path(bindings['OriginalQtCapFingerFreshArcTarget']['source']).read_text()
old_body = old_text[old_text.index(start):old_text.index(end)]
raw_text = source_text[target]
raw_body = raw_text[raw_text.index(start):raw_text.index(end)]
literal_body = source_text[literal].split(f'{raw} ↔\n', 1)[1].split(' := Iff.rfl', 1)[0]
main_body = source_text[main].split(f'theorem {consumer} :\n', 1)[1].split(f' :=\n  {raw}_literal.mp', 1)[0]
assert literal_body == main_body
hoist = '\n    let EnhancedArcRead :='
inputs = '\n    {q : ℂ × ℂ | q.1 ∈ interior complexLens'
added_inputs = ("    Continuous S →\n"
    "    {z : ℂ | z ∈ interior complexLens ∧ β z ∈ range S}.Finite →\n"
    "    Disjoint (β '' interior complexLens) (range S ∩ (g '' K)) →\n")
call = '                      SphereQtTail (B 1) (G 1) G Pmove (O ∪ U) W pNext yNext γNext)'
assert raw_body.count(hoist) == raw_body.count(added_inputs) == raw_body.count(call) == 1
assert raw_body.endswith(call)
restored = (raw_body[:raw_body.index(hoist)] + raw_body[raw_body.index(inputs):raw_body.index(call)]).replace(added_inputs, '')
assert restored.rstrip().removesuffix(' ∧') + ')' == old_body
arc_marker = '      pipingArcAvoidanceRead D βa pa ya t₀ obstacles γa'
arc_source = Path(bindings['NativeWhitneyPipingCellAvoidanceTarget']['source']).read_text()
arc_read = arc_source[arc_source.index('  let q := planeCoordinates.symm (upper t₀)'):].split('\n\ndef nativeWhitneyPipingArcFiniteAvoidanceTarget', 1)[0]
renames = {'β': 'βa', 'p': 'pa', 'y': 'ya', 'B': 'obstacles', 'γ': 'γa'}
arc_read = re.sub(r'(?<!\w)(β|p|y|B|γ)(?!\w)', lambda m: renames[m[0]], arc_read)
arc_read = '\n'.join('    ' + line for line in arc_read.splitlines())
tube_marker = 'nativeWholeArcTubeRead Γ Qstar Tarc rArc ∧'
tube_read = '''(0 < rArc ∧
          (∀ t ∈ Icc (0 : ℝ) 1, Tarc (t,0) = Γ t) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, (fun s : ℝ => Tarc (s,0)) =ᶠ[𝓝 t] Γ) ∧
          (∀ q : ClosedArcTubeDomain rArc, (q.1.val,q.2.val) ∈ Tarc.source) ∧
          IsClosedEmbedding (fun q : ClosedArcTubeDomain rArc => Tarc (q.1.val,q.2.val)) ∧
          (∀ q : ClosedArcTubeDomain rArc, Tarc (q.1.val,q.2.val) ∉ Qstar) ∧
          (∀ z ∈ Tarc.source, JFour.IsInteriorPoint (Tarc z))) ∧'''
assert raw_body.count(arc_marker) == raw_body.count(tube_marker) == 1
assert raw_body.replace(arc_marker, arc_read).replace(tube_marker, tube_read) == literal_body
assert source_text[core].count('ActualOriginalQtCapFingerPuncturedRoom.originalQtCapFingerPuncturedRoomTarget_holds') == 1
assert source_text[detour].count('ActualOriginalRelativeLensGeometry.originalRelativeLensGeometryTarget_holds') == 1
assert source_text[arc].count(':= nativeWhitneyPipingArcFiniteAvoidanceTarget_holds') == 1

assert {p.stem for p in (root / 'source').glob('*.lean')} == set(modules)
coord_file = Path('coord/lead/tasks') / task / 'task.json'
frozen_task = json.loads(git_blob(integration, coord_pin, coord_file))
assert frozen_task['raw_frozen'] and frozen_task['core_authorized'] and not frozen_task['producer_proved']
assert frozen_task['raw_freeze_commit'] == proof_pin and frozen_task['raw_source_commit'] == source_pin
freeze_time = int(subprocess.check_output(['git', '-C', str(codex), 'show', '-s', '--format=%ct', proof_pin]))
attempts, accepted = [], {}
for receipt in sorted((root / 'build').glob('*.json')):
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-\d{3,}\.json', receipt.name):
        continue
    row = read(receipt)
    module = row['module']
    assert module in modules
    source = root / 'source' / (module + '.lean')
    obj = root / 'objects' / (module + '.olean')
    assert row['command'] == [env['lean'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000',
                              '--root=' + str(root / 'source'), str(source), '-o', str(obj)]
    assert row['cwd'] == str(root) and row['wrapper_sha256'] == digest(driver)
    assert row['environment_sha256'] == config_sha and Path(row['environment_snapshot']) == config_snapshot
    bind_receipt(row)
    log = Path(row['log_path']).read_text()
    row.update(source=str(source), receipt=str(receipt), receipt_sha256=digest(receipt), log=row['log_path'],
               warnings=len(re.findall(r'\bwarning:', log)), accepted=False)
    if module not in (target, literal):
        assert datetime.fromisoformat(row['started_at']).timestamp() >= freeze_time
    if row['exit_code'] == 0 and row['source_sha256'] == digest(source) and row['warnings'] == 0:
        assert module not in accepted and first_object(module) == obj
        bind_success(row, source, obj)
        if module != audit:
            assert re.search(r'depends on axioms: \[propext,\s+Classical.choice,\s+Quot.sound\]', log)
        row.update(first_object=str(obj), object_sha256=digest(obj), accepted=True)
        accepted[module] = row
    attempts.append(row)
assert set(accepted) == set(modules)
assert accepted[literal]['source_sha256'] == frozen_task['raw_source_sha256']
for module in (target, literal):
    row = accepted[module]
    for field in ('source', 'receipt', 'source_snapshot', 'log'):
        same_git(Path(row[field]), codex, raw_refs)
for before, after in ((target, literal), (literal, arc), (literal, transport), (transport, detour),
                      (arc, core), (detour, core), (core, main), (main, audit)):
    assert accepted[before]['finished_at'] <= accepted[after]['started_at']

resolved_imports = {}
for module, row in accepted.items():
    assert not any((p / (module + suffix)).is_file() for p in (*parent_paths, lean_lib)
                   for suffix in ('.lean', '.olean'))
    resolved_imports[module] = {}
    for dep in imports(row['source']):
        obj = first_object(dep)
        if dep not in modules:
            assert obj == first_object(dep, parent_paths)
        resolved_imports[module][dep] = dict(first_object=str(obj), sha256=digest(obj))
    code = re.sub(r'/-.*?-/', '', source_text[module], flags=re.S)
    code = re.sub(r'--[^\n]*|#print axioms[^\n]*|"[^"]*"', '', code)
    assert not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', code)

gate = Path(accepted[audit]['log']).read_text()
summary, = re.findall(
    r'^ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]$',
    gate, re.M)
owned, private, generated, closure, supplier_count, exact, literals = map(int, summary)
assert (supplier_count, exact, literals) == (13, 1, 1)
assert len(re.findall(r'^AUDIT ', gate, re.M)) == owned
assert len(re.findall(r'^SUPPLIED ', gate, re.M)) == exact
assert len(re.findall(r'^EXACT_LITERAL_CONSUMER ', gate, re.M)) == literals
assert f'SUPPLIED {namespace}{raw}_holds {namespace}{raw} LITERAL {namespace}{raw}_literal' in gate.splitlines()
assert f'EXACT_LITERAL_CONSUMER {namespace}{consumer} {namespace}{raw}_holds {namespace}{raw}_literal' in gate.splitlines()
provider_rows = re.findall(r'^PROVIDER (\S+) (\S+)$', gate, re.M)
assert len(provider_rows) == len(set(provider_rows)) == supplier_count
providers = []
for module, name in provider_rows:
    obj = first_object(module)
    binding = accepted[module] if module in (arc, transport, detour) else lib if module == lib_module else bindings[module]
    assert str(obj) == binding.get('object', binding.get('first_object')) and digest(obj) == binding['object_sha256']
    providers.append(dict(module=module, name=name, object=str(obj), sha256=digest(obj)))
direct_rows = re.findall(r'^DIRECT (\S+) (\S+)$', gate, re.M)
assert len(direct_rows) == len(set(direct_rows)) == 15
assert {name for _, name in direct_rows} == {row['name'] for row in providers}

reviewed_sources = {
    arc: ('/root/native_pairs_gate', '18aea9ec265f647918a6ddc94add018ca8a7216efd237aaff60cd690ad224ae5'),
    transport: ('/root/close_mixed_cell', 'cce9c1de460cc06ee32f0bdaf2fc3529a3c5aa3f4dd9bf5c75c97ae5bbf0a040'),
    detour: ('/root/close_mixed_cell', 'e4049e71e4ecb9409015a7caa1f1074b7728c04ce9ad736ed42776fa080dd2f9'),
    core: ('/root/close_mixed_cell', 'f61a71a423aac6bf5e31c90e5954839c01a3538eaafcb42cd3cb8ab5ed123a71'),
}
assert all(accepted[module]['source_sha256'] == sha for module, (_, sha) in reviewed_sources.items())

result = dict(status='AUTHOR_COMPILED_SOURCE_BOUND_STD3_ACTUAL_ORIGINAL_QT_CAP_FINGER_SPHERE_QT_WINDOW',
    author='root desktop Codex with /root/close_mixed_cell ArcAux, /root/corner_germs Transport, and /root/native_pairs_gate Main/Audit and binding',
    task=task, at=datetime.now(timezone.utc).isoformat(), accepted=[accepted[m] for m in modules],
    accepted_mathematical_modules=7, accepted_gate_modules=1, owned=owned, private=private, generated=generated,
    actual_closure=closure, exact_targets=exact, full_literals=literals, standard_axioms=std3, suppliers=providers,
    direct_proof_consumptions=[dict(user=u, supplier=s) for u, s in direct_rows], direct_imports=resolved_imports,
    parent_environment=env['parent_environment'], proof_environment=dict(sha256=config_sha, paths=len(paths)),
    first_object_aliases=aliases, bound_parent_suppliers=bindings, inherited_supplier_evidence=archived,
    bound_interiority_library_provider=lib,
    exact_raw_pins=dict(proof=proof_pin, source=source_pin, coord=coord_pin),
    raw_source_review=dict(reviewer='/root/corner_germs', status='SCOPED_SOURCE_AND_OFFICIAL_EVIDENCE_PASS',
        target_sha256=accepted[target]['source_sha256'], literal_sha256=accepted[literal]['source_sha256'],
        independent_recompile=False), retained_original_fresh_arc_body_bytes=len(old_body.encode()),
    scoped_proof_source_reviews=[dict(module=module, reviewer=reviewer, source_sha256=sha,
        status='SCOPED_SOURCE_PASS', independent_recompile=False)
        for module, (reviewer, sha) in reviewed_sources.items()],
    attempts_preserved=attempts, official_compiler_calls=len(attempts),
    failed_attempts=sum(row['exit_code'] != 0 for row in attempts),
    warning_attempts=sum(row['warnings'] > 0 for row in attempts),
    guard_hits=sum(bool(row['watchdog_reason']) for row in attempts),
    enhanced_same_arc_finite_sphere_avoidance_and_actual_Qstar_tube=True,
    same_F_current_cap_relative_lens_detour_and_literal_Qt_safe_window=True,
    transported_terminal_exact_native_reads_puncture_and_current_cap_fibres=True,
    new_preservation_of_arbitrary_old_Q_or_closed_added_cells=False,
    second_matched_strip_or_finger_or_finite_repetition_proved=False,
    independent_recompile=False, original_theorem_complete=False)
output = root / 'VERIFICATION.json'
output.write_text(json.dumps(result, indent=2) + '\n')
print('PASS', len(accepted), 'modules; closure', closure, 'VERIFICATION', digest(output))
