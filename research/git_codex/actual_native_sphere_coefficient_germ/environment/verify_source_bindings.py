#!/usr/bin/env python3
"""Bind the exact germ contract, selected providers and actual audit to source bytes."""
import datetime
import hashlib
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
env_file = root / 'environment/environment.json'
driver = root / 'environment/build.py'
base_file = root / 'environment/BASELINE.json'
env, baseline = read(env_file), read(base_file)
parent_file = Path(env['parent_environment'])
parent_verification = parent_file.parent.parent / 'VERIFICATION.json'
parent_snapshot = root / 'environment/parent_environment.json'
parent = read(parent_snapshot)
parent_paths = [Path(p) for p in parent['LEAN_PATH'].split(':')]
paths = [Path(p) for p in env['LEAN_PATH'].split(':')]
assert sha(parent_file) == sha(parent_snapshot) == baseline['parent_environment_sha256']
assert sha(parent_verification) == baseline['parent_verification_sha256']
assert paths == [root / 'objects', root / 'source', *parent_paths]
assert not env['explicit_after_parent_paths']
for key in ('lean', 'watchdog', 'explicit_module_aliases', 'compatibility_overlay_sha256'):
    assert env[key] == parent[key]
assert env['watchdog']['timeout_seconds'] == 240
assert env['watchdog']['rss_limit_bytes'] == 8589934592
assert sha(env_file) == baseline['environment_sha256']
assert sha(driver) == baseline['driver_sha256'] == sha(parent_file.parent / 'build.py')
assert baseline['raw_frozen']


def first(module, search=paths):
    name = module.replace('.', '/') + '.olean'
    return next(p / name for p in search if (p / name).is_file())


def source_receipt(module, source, obj, own=False):
    build = source.parent.parent / 'build'
    candidates = []
    for path in sorted(build.glob(module + '-*.json')):
        rec = read(path)
        if rec['exit_code'] == 0 and rec['source_sha256'] == sha(source) and rec.get('olean_sha256') == sha(obj):
            candidates.append((path, rec))
    assert candidates, (module, source, obj)
    path, rec = candidates[-1]
    assert rec['source_sha256'] == rec['source_sha256_after'] == rec['source_snapshot_sha256'] == sha(rec['source_snapshot'])
    assert Path(rec['source_snapshot']).read_bytes() == source.read_bytes()
    assert sha(rec['log_path']) == rec['log_sha256']
    assert sha(rec['environment_snapshot']) == rec['environment_sha256'] == rec['environment_sha256_after']
    assert rec['raw_exit_code'] == 0 and rec['watchdog_reason'] is None
    assert '-DmaxHeartbeats=8000000' in rec['command']
    log = Path(rec['log_path']).read_text()
    assert not re.search(r'error:|sorryAx', log)
    if own:
        assert rec['environment_sha256'] == sha(env_file) and rec['wrapper_sha256'] == sha(driver)
        assert 'warning:' not in log
    return dict(module=module, source=str(source), source_sha256=sha(source),
        first_object=str(obj), object_sha256=sha(obj), receipt=str(path), receipt_sha256=sha(path),
        source_snapshot_sha256=rec['source_snapshot_sha256'], log=rec['log_path'], log_sha256=rec['log_sha256'],
        environment_snapshot=rec['environment_snapshot'], environment_sha256=rec['environment_sha256'],
        warnings=log.count('warning:'), rebuilt_here=own)


ns = 'NativeSphereCoefficientGerm'
owned = [ns + suffix for suffix in ('Target', 'Literal', 'Core', 'Main')] + ['Audit' + ns]
assert sorted(owned) == sorted(p.stem for p in (root / 'source').glob('*.lean'))
accepted = []
for module in owned:
    source = root / 'source' / (module + '.lean')
    obj = first(module)
    assert obj == root / 'objects' / (module + '.olean')
    assert not any((p / (module + ext)).is_file() for p in parent_paths for ext in ('.lean', '.olean'))
    accepted.append(source_receipt(module, source, obj, own=True))
for pin, actual in zip(baseline['selected_raw'], accepted[:2], strict=True):
    assert all(pin[k] == actual[k] for k in pin)

gate = Path(accepted[-1]['log']).read_text()
g = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS 1 LITERALS 1 STD3', gate)
assert g and int(g[5]) == 8
for marker in ('SUPPLIED', 'LITERAL'):
    assert len(re.findall(r'^' + marker + ' ', gate, re.M)) == 1
uses = re.findall(r'^USES (.+)$', gate, re.M)
assert len(set(uses)) == len(uses) == int(g[5])
runtime = re.findall(r'^INHERITED_CORE_IMPLEMENTATION (\S+) (\S+)$', gate, re.M)
allow_runtime = {'Lean.Name.anonymous', 'Lean.Name.str', 'Nat.repr', 'List.attachWith', 'Array.foldlM'}
assert all(n in allow_runtime for n, _ in runtime)

providers, library = [], []
for module in sorted((set(re.findall(r'^PROVIDER (\S+) ', gate, re.M)) - set(owned)) | {'NativeSpherePlaneCoefficientUnitMain'}):
    obj = first(module)
    assert obj == first(module, parent_paths)
    if module.startswith('Mathlib.'):
        resolved = obj.resolve(strict=True)
        package = Path(str(resolved).split('/.lake/build/lib/lean/', 1)[0])
        source = package / (module.replace('.', '/') + '.lean')
        companions = [dict(path=str(p), sha256=sha(p)) for ext in ('.private', '.server')
                      if (p := Path(str(obj) + ext)).is_file()]
        library.append(dict(module=module, source=str(source), source_sha256=sha(source),
            first_object=str(obj), resolved_object=str(resolved), object_sha256=sha(obj),
            companion_objects=companions, rebuilt_here=False, historical_receipt_bound=False))
    else:
        source = obj.resolve().parent.parent / 'source' / (module + '.lean')
        providers.append(source_receipt(module, source, obj))

source = lambda suffix: (root / 'source' / (ns + suffix + '.lean')).read_text()
raw = source('Target').split('def nativeSphereCoefficientGermTarget : Prop :=\n', 1)[1].split('\n\nend ', 1)[0]
literal = source('Literal').split('nativeSphereCoefficientGermTarget ↔\n  (', 1)[1].split(') := Iff.rfl', 1)[0]
main = source('Main').split('theorem actual_native_sphere_coefficient_germ_literal :\n', 1)[1].split(' :=\n', 1)[0]
assert raw == '  ' + literal == main
assert all(t in raw for t in ('(h : S p = g y) (h0 : S0 p = g y)', '(_hGerm : S =ᶠ[𝓝 p] S0)',
    '(u w : EuclideanSpace ℝ (Fin 2))', 'orientedSpherePlaneCoefficient oX S g p y h u w =',
    'orientedSpherePlaneCoefficient oX S0 g p y h0 u w'))
assert not any(t in raw for t in ('MDifferentiable', 'positiveFrame', 'Surjective', 'mfderiv'))
core = source('Core')
assert all(t in core for t in ('hGerm.mfderiv_eq (I := SphereModel) (I\' := JFour)',
    'tangentTransport_apply_native h.symm v', 'tangentTransport_apply_native h0.symm v',
    'rw [hsphere, hplane, hGerm.eq_of_nhds]'))
for module in owned:
    code = (root / 'source' / (module + '.lean')).read_text()
    code = re.sub(r'/\-.*?\-/', '', code, flags=re.S)
    code = re.sub(r'--[^\n]*|#print axioms[^\n]*|"[^"]*"', '', code)
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', code), module

attempts = []
for path in sorted((root / 'build').glob('*-*.json')):
    rec = read(path)
    assert sha(rec['source_snapshot']) == rec['source_snapshot_sha256'] == rec['source_sha256'] == rec['source_sha256_after']
    assert sha(rec['log_path']) == rec['log_sha256']
    assert sha(rec['environment_snapshot']) == rec['environment_sha256'] == rec['environment_sha256_after'] == sha(env_file)
    assert rec['wrapper_sha256'] == sha(driver)
    assert rec['command'][0] == env['lean'] and '-DmaxHeartbeats=8000000' in rec['command']
    attempts.append(dict(receipt=str(path), receipt_sha256=sha(path), source_sha256=rec['source_sha256'],
        exit_code=rec['exit_code'], watchdog_reason=rec['watchdog_reason'],
        warnings=Path(rec['log_path']).read_text().count('warning:'),
        accepted_current=any(a['receipt'] == str(path) for a in accepted)))

v = dict(status='ACTUAL_NATIVE_SPHERE_COEFFICIENT_GERM_SOURCE_BOUND_STD3', task=baseline['task'],
    at=datetime.datetime.now(datetime.timezone.utc).isoformat(), accepted=accepted, owned=int(g[1]),
    private=int(g[2]), generated=int(g[3]), actual_closure=int(g[4]), suppliers=uses,
    exact_targets=1, full_literals=1, standard_axioms=['propext', 'Classical.choice', 'Quot.sound'],
    actual_runtime_mappings=runtime, runtime_whitelist=sorted(allow_runtime), selected_providers=providers,
    selected_library_context_pins=library, parent_verification=str(parent_verification),
    parent_verification_sha256=sha(parent_verification), parent_environment_sha256=sha(parent_file),
    environment_sha256=sha(env_file), driver_sha256=sha(driver), own_two_plus_entire_parent_exact=True,
    explicit_after_parent_paths=[], aliases_unchanged=True, raw_freeze_root_reported=baseline['root_freeze_proof'],
    raw_source_integration_root_reported=baseline['root_freeze_source_integration'], baseline_sha256=sha(base_file),
    complete_raw_literal_byte_match=True, watchdog=env['watchdog'], max_heartbeats=8000000,
    lean_binary_sha256=sha(env['lean']), official_compiler_calls=len(attempts),
    failed_attempts=sum(a['exit_code'] != 0 for a in attempts),
    guard_hits=sum(bool(a['watchdog_reason']) for a in attempts), historical_warnings=sum(a['warnings'] for a in attempts),
    attempts_preserved=attempts, same_point_any_frame_native_germ_supplier=True, original_theorem_complete=False,
    independent_review_claimed=False, whole_library_rebuilt=False, Git_operations=False,
    network_or_new_models=False, binder_sha256=sha(__file__))
(root / 'VERIFICATION.json').write_text(json.dumps(v, indent=2) + '\n')
print(json.dumps({k: v[k] for k in ('status', 'owned', 'private', 'generated', 'actual_closure',
    'official_compiler_calls', 'failed_attempts', 'guard_hits', 'historical_warnings')}, indent=2))
