"""Independent empty-prefix fresh2; selected old pairs are reused read-only."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
A = W.parent / 'two_handle_original_restoration'
PEERS = [W.parent / 'two_handle_compression_peer', W.parent / 'two_handle_geometry_peer']
MODS = ['TwoHandleGermTransport', 'OriginalCubicalTwoHandleRestoration']
EV, OBJ = W / 'evidence', W / 'evidence/objects'
read = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert not EV.exists(), 'Preserve previous attempts rather than overwrite evidence'
lock = read(W / 'REVIEW_INPUT_LOCK.json')
assert sha(A / 'FINAL_FREEZE.json') == lock['author_final_sha256']
controls, freeze_checks = {}, {}


def pin(path, wanted=None):
    p = Path(path).resolve(strict=True)
    actual = sha(p)
    assert wanted is None or actual == wanted, ('Frozen source/artifact drift', str(p), actual, wanted)
    if str(p) in controls:
        assert controls[str(p)] == actual
    controls[str(p)] = actual


for folder in [A, *PEERS]:
    manifest = folder / 'FINAL_FREEZE.json'
    pin(manifest)
    checked = {}
    for name, row in read(manifest)['files'].items():
        p = Path(name)
        p = p if p.is_absolute() else folder / p
        expected = row['sha256'] if isinstance(row, dict) else row
        pin(p, expected)
        checked[str(p)] = expected
    freeze_checks[str(folder)] = checked
for path, expected in lock['sources'].items():
    pin(path, expected)
old = read(A / 'evidence/old-object-lock.json')
direct = read(A / 'evidence/direct-source-object-provenance.json')
cfg = read(A / 'evidence/environment.json')
base_paths = [Path(p) for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(A)]
assert base_paths and all(p.is_dir() for p in base_paths)
assert all(not (p / (m + '.olean')).exists() for p in base_paths for m in MODS)
tool = Path(cfg['tool']).resolve(strict=True)
toolroot = tool.parent.parent
old_before = read(A / 'evidence/hashes-before.json')
assert old_before == read(A / 'evidence/hashes-after.json')
for path, expected in old_before.items():
    pin(path, expected)
pairs = {}


def actual_source(module, physical):
    if module in direct:
        p = Path(direct[module]['source'])
        pin(p, direct[module]['source_sha256'])
        return p, 'EXACT_FROZEN_DIRECT_SOURCE'
    rel = module.replace('.', '/') + '.lean'
    tag = '/.lake/build/lib/lean/'
    candidates = []
    if tag in str(physical):
        candidates.append(Path(str(physical).split(tag)[0]) / rel)
    if physical.is_relative_to(toolroot / 'lib/lean'):
        candidates += [toolroot / 'src/lean' / rel, toolroot / 'src/lean/lake' / rel]
    for p in candidates:
        if p.is_file():
            return p, 'CURRENT_NATIVE_REFERENCE_SOURCE_HASH_RECORDED_NO_NEW_MATH_REVIEW'
    raise AssertionError(('Unmapped actual inherited source', module, str(physical)))


for module, row in old.items():
    rel = module.replace('.', '/') + '.olean'
    selected = next((p / rel for p in base_paths if (p / rel).is_file()), None)
    assert selected is not None, ('Missing selected dependency', module)
    physical = selected.resolve(strict=True)
    assert physical == Path(row['physical_object']).resolve(), ('Inherited object selection mismatch', module)
    pin(physical, row['sha256'])
    source, source_status = actual_source(module, physical)
    pin(source)
    pairs[module] = {'source': str(source), 'source_sha256': sha(source),
        'source_status': source_status, 'selected_object': str(selected),
        'physical_object': str(physical), 'object_sha256': row['sha256'],
        'exact_prior_manifest': row['exact_prior_manifest']}
for module, row in direct.items():
    assert pairs[module]['source_sha256'] == row['source_sha256']
    assert pairs[module]['object_sha256'] == row['object_sha256']
assert 'LashofHandleContract' in pairs
assert not any(m.endswith('.LashofHandleContract') for m in pairs)
assert not set(['TwoHandleFiniteCharts', 'GenericFiniteFactorizationCover',
    'SampleCollarRegions', 'TwoHandleInitialPatch', 'TwoHandleTwoStageExtension',
    'ParameterLocalGermExtension', 'FixedFactorizationChartExtension']).intersection(pairs)
EV.mkdir()
OBJ.mkdir()
assert not list(OBJ.iterdir())
cfg.update(cwd=str(W), LEAN_PATH=':'.join(map(str, [OBJ, *base_paths])),
    scope='Independent nonauthor fresh2: genuine p2 source restoration; hmodel explicit',
    own_prefix_initially_empty=True, author_target_fallback=False,
    formal_prerequisites_all_accepted=False, old_closure_rebuilt=False)
save = lambda name, value: (EV / name).write_text(json.dumps(value, indent=2) + '\n')
save('environment.json', cfg)
save('frozen-prerequisite-checks.json', freeze_checks)
save('inherited-source-object-pairs.json', pairs)
save('direct-source-object-provenance.json', direct)
reader = EV / 'AllOwned.input'
reader.write_text('import OriginalCubicalTwoHandleRestoration\nimport Lean\n' + r'''open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let owners : Array Name := #[`TwoHandleGermTransport, `OriginalCubicalTwoHandleRestoration]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if owners.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected target declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
#check @LashofTwoHandleGermTransport.exists_straightened_front
#check @LashofTwoHandleGermTransport.restore_handle_extension
#check @LashofOriginalCubicalTwoHandleRestoration.CubicalIndexTwoHandleInput
#check @LashofOriginalCubicalTwoHandleRestoration.identity_input_data
#check @LashofOriginalCubicalTwoHandleRestoration.cubicalIndexTwoHandle_of_modelFamilyExtension
''')
for p in [Path(__file__), W / 'REVIEW_INPUT_LOCK.json', W / 'SEMANTIC_REVIEW.md', tool,
          reader, EV / 'environment.json']:
    pin(p)
env = {k: v for k, v in os.environ.items() if k in {
    'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
env.update(LEAN_PATH=cfg['LEAN_PATH'], PYTHONDONTWRITEBYTECODE='1')
version = subprocess.check_output([str(tool), '--version'], env=env, text=True, timeout=30).strip()
assert version == 'Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
save('hashes-before.json', controls)
print('Locked author30 + compression18 + geometry13; selected inherited pairs', len(pairs), flush=True)
runs = []


def run(label, path, output=None):
    command = [str(tool), '-DautoImplicit=false', '-DmaxHeartbeats=4000000']
    command += ['--root=' + str(A), str(path), '-o', str(output)] if output else ['--stdin']
    start = time.monotonic()
    result = subprocess.run(command, cwd=W, env=env, input=None if output else path.read_text(),
        capture_output=True, text=True, timeout=240)
    log = result.stdout + result.stderr
    (EV / (label + '.log')).write_text(log)
    runs.append({'label': label, 'command': command, 'exit_code': result.returncode,
        'seconds': time.monotonic() - start, 'source_sha256': sha(path),
        'log_sha256': sha(EV / (label + '.log')),
        'object_sha256': sha(output) if output and output.exists() else None})
    save('runs.json', runs)
    print(label, result.returncode, len(log.encode()), flush=True)
    assert result.returncode == 0 and not re.search(r'warning:|error:|sorryAx', log), log[-10000:]
    if output:
        assert not log
    return log


for module in MODS:
    run(module, A / (module + '.lean'), OBJ / (module + '.olean'))
log = run('native-all-owned', reader)
loads, declarations = {}, []
for line in log.splitlines():
    if line.startswith('LOAD\t'):
        _, module, path = line.split('\t')
        assert module not in loads
        loads[module] = path
    elif line.startswith('DECL\t'):
        _, module, name, internal, private, axioms = line.split('\t')
        declarations.append({'module': module, 'name': name, 'internal': internal == 'true',
            'private': private == 'true', 'axioms': axioms})
assert set(loads) == set(pairs) | set(MODS)
for module in MODS:
    assert loads[module] == str(OBJ / (module + '.olean')), ('Nonfresh target selected', module)
for module, row in pairs.items():
    assert loads[module] == row['selected_object'], ('Actual inherited selection mismatch', module)
    assert Path(loads[module]).resolve() == Path(row['physical_object'])
author_names = {(r[0], r[1]) for r in read(A / 'evidence/all-owned.json')}
assert {(r['module'], r['name']) for r in declarations} == author_names
assert len(declarations) == len(author_names)
after = {p: sha(p) for p in controls}
save('hashes-after.json', after)
assert after == controls, 'Source/cache/control changed during independent gate'
save('actual-loader.json', loads)
save('all-owned.json', declarations)
v = {'status': 'INDEPENDENT_NONAUTHOR_FRESH2_ALL_OWNED_PASS_CONDITIONAL_HMODEL',
    'recorded_utc': datetime.now(timezone.utc).isoformat(), 'tool_version': version,
    'reviewer_authored_targets': False, 'sources': lock['sources'], 'whole_source_lines_read': lock['lines'],
    'objects': {m: {'path': str(OBJ / (m + '.olean')), 'sha256': sha(OBJ / (m + '.olean'))} for m in MODS},
    'fresh_whole_sources': 2, 'source_diagnostics': 0, 'own_prefix_initially_empty': True,
    'author_target_fallback': False, 'all_owned': len(declarations),
    'all_owned_by_module': {m: sum(d['module'] == m for d in declarations) for m in MODS},
    'noninternal_nonprivate': sum(not d['internal'] and not d['private'] for d in declarations),
    'private': sum(d['private'] for d in declarations),
    'internal_including_private': sum(d['internal'] for d in declarations),
    'private_and_generated_included': True, 'std3_and_strict_safety': True,
    'author_native_owned_names_exactly_reproduced': True,
    'actual_loader_count': len(loads), 'inherited_main_objects_rehashed': len(pairs),
    'actual_inherited_sources_hashed': len(pairs), 'exact_frozen_direct_source_pairs': len(direct),
    'native_reference_source_hashes_are_snapshot_not_new_historical_acceptance': True,
    'locked_source_object_control_files': len(controls), 'hashes_fixed_before_after': True,
    'author_frozen_artifacts_checked': len(freeze_checks[str(A)]),
    'peer_frozen_artifacts_checked': {p.name: len(freeze_checks[str(p)]) for p in PEERS},
    'hmodel_explicit_and_unproved_by_these_targets': True,
    'whole_original_front_core_same_g_common_germ': True,
    'single_flat_contract': True, 'reviewer_finitecharts_not_imported': True,
    'old_compatibility_reciprocal_acceptance_upgraded': False,
    'old_proofs_rebuilt_or_recensused': False, 'all_old_companions_rehashed': False,
    'Git_commands': False, 'production_or_old_source_edits': False,
    'root_or_opposite_engineer_acceptance_claimed': False,
    'full_p2_B_S2_or_Poincare_proved': False, 'runs': runs}
save('verification.json', v)
(W / 'verification.json').write_text(json.dumps(v, indent=2) + '\n')
print(json.dumps({k: v[k] for k in ['status', 'all_owned', 'all_owned_by_module',
    'noninternal_nonprivate', 'actual_loader_count', 'locked_source_object_control_files']}, indent=2), flush=True)
