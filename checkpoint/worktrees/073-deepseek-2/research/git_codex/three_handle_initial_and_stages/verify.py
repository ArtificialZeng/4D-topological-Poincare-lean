"""Author actual p3 source fresh5/all-owned. Old closures remain read-only."""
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
G = W.parent / 'three_handle_geometry'
PEER = W.parent / 'two_handle_stages_peer'
INITIAL = W.parent / 'two_handle_initial_patch'
LEGACY = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
MODS = ['ThreeHandleCollarRegions', 'ThreeHandleInitialPatch', 'ThreeHandleSeamGoodPosition',
        'ThreeHandleTwoStageExtension', 'ThreeHandleNormalizedExtension']
SOURCES = [W / (m + '.lean') for m in MODS]
EV, OBJ = W / 'evidence', W / 'evidence/objects'
read = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert not EV.exists(), 'Never overwrite previous gate evidence'
source_freeze = read(W / 'SOURCE_FREEZE.json')
assert source_freeze['source_order'] == MODS
assert source_freeze['sources'] == {str(p): sha(p) for p in SOURCES}
controls = {}


def pin(path, expected=None):
    p = Path(path).resolve(strict=True)
    actual = sha(p)
    assert expected is None or expected == actual, ('Frozen prerequisite drift', str(p), actual, expected)
    assert str(p) not in controls or controls[str(p)] == actual
    controls[str(p)] = actual


def check_freeze(folder):
    p = folder / 'FINAL_FREEZE.json'
    pin(p)
    freeze = read(p)
    for name, value in freeze['files'].items():
        target = Path(name)
        target = target if target.is_absolute() else folder / target
        pin(target, value['sha256'] if isinstance(value, dict) else value)
    return len(freeze['files'])


freeze_counts = {str(p): check_freeze(p) for p in [G, PEER]}
geo_v = read(G / 'evidence/verification.json')
assert geo_v['status'] == 'AUTHOR_FRESH2_ALL_OWNED_PASS_PENDING_PEER'
assert geo_v['pass'] and geo_v['all_owned_count'] == 83
expected = {}
for bank in [PEER / 'evidence/old-object-lock.json',
             INITIAL / 'evidence/old-object-lock.json', G / 'evidence/old-object-lock.json']:
    pin(bank)
    for module, row in read(bank).items():
        expected.setdefault(module, []).append({
            'physical_object': row['physical_object'],
            'sha256': row.get('sha256', row.get('sha256_before')),
            'prior_manifest': str(bank)})
for module in ['ThreeHandleGeometry', 'ThreeHandleCollarDisplacement']:
    obj = G / 'evidence/objects' / (module + '.olean')
    src = G / (module + '.lean')
    pin(src, geo_v['sources'][str(src)])
    pin(obj)
    expected[module] = [{'physical_object': str(obj.resolve()), 'sha256': sha(obj),
                         'prior_manifest': str(G / 'FINAL_FREEZE.json')}]

direct = {}
for p in [PEER / 'evidence/direct-source-object-provenance.json',
          INITIAL / 'evidence/direct-source-object-provenance.json',
          G / 'evidence/direct-source-object-provenance.json']:
    pin(p)
    for module, row in read(p).items():
        if row.get('selected_object') and not module.startswith('TwoHandle'):
            direct.setdefault(module, row)
for module in ['ThreeHandleGeometry', 'ThreeHandleCollarDisplacement']:
    src, obj = G / (module + '.lean'), G / 'evidence/objects' / (module + '.olean')
    direct[module] = {'source': str(src), 'source_sha256': sha(src),
                     'selected_object': str(obj), 'object_sha256': sha(obj),
                     'role': 'AUTHOR_FRESH2_ALL83_PENDING_PEER_GENUINE_P3'}
for row in read(W / 'template-provenance.json'):
    pin(row['original'], row['original_sha256'])

cfg = read(W / 'development/environment.json')
paths = [Path(p) for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(W)]
assert all(p.is_dir() and not (p / (m + '.olean')).exists() for p in paths for m in MODS)
assert not any('/two_handle_initial_patch' in str(p) or '/two_handle_stages/' in str(p)
               or '/two_handle_geometry' in str(p) for p in paths)
tool = Path(cfg['tool']).resolve(strict=True)
EV.mkdir()
OBJ.mkdir()
assert not list(OBJ.iterdir())
cfg.update(cwd=str(W), LEAN_PATH=':'.join(map(str, [OBJ, *paths])),
           scope='AUTHOR actual Side3×FreeFin1 p3 special-data five-source normalized original-time extension',
           own_prefix_initially_empty=True, target_fallback=False,
           formal_prerequisites_all_accepted=False)
save = lambda name, data: (EV / name).write_text(json.dumps(data, indent=2) + '\n')
save('environment.json', cfg)
env = {k: v for k, v in os.environ.items() if k in {
    'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
env.update(LEAN_PATH=cfg['LEAN_PATH'], PYTHONDONTWRITEBYTECODE='1')
version = subprocess.check_output([str(tool), '--version'], env=env, text=True, timeout=30).strip()
assert version == 'Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
runs = []


def run(label, path, output=None):
    command = [str(tool), '-DautoImplicit=false', '-DmaxHeartbeats=4000000']
    command += ['--root=' + str(W), str(path), '-o', str(output)] if output else ['--stdin']
    start = time.monotonic()
    proc = subprocess.run(command, cwd=W, env=env, input=None if output else path.read_text(),
                          capture_output=True, text=True, timeout=300)
    result = proc.stdout + proc.stderr
    (EV / (label + '.log')).write_text(result)
    runs.append({'label': label, 'command': command, 'exit_code': proc.returncode,
                 'seconds': time.monotonic() - start, 'input_sha256': sha(path),
                 'log_sha256': sha(EV / (label + '.log')),
                 'object_sha256': sha(output) if output and output.exists() else None})
    save('runs.json', runs)
    print(label, proc.returncode, len(result.encode()), flush=True)
    assert proc.returncode == 0 and not re.search(r'warning:|error:|sorryAx', result), result[-12000:]
    if output:
        assert not result
    return result


imports = list(dict.fromkeys(module for p in SOURCES
    for module in re.findall(r'^import (\S+)', p.read_text(), re.M) if module not in MODS))
prior_input = EV / 'PriorLoader.input'
prior_input.write_text(''.join('import ' + m + '\n' for m in imports) + '''import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
prior_log = run('prior-loader', prior_input)
prior = dict(line.split('\t')[1:] for line in prior_log.splitlines() if line.startswith('LOAD\t'))
assert not any(m in prior for m in MODS)
assert not any(m in prior for m in ['TwoHandleGeometry', 'TwoHandleCollarDisplacement',
    'TwoHandleCollarRegions', 'TwoHandleInitialPatch', 'TwoHandleSeamGoodPosition',
    'TwoHandleTwoStageExtension', 'TwoHandleNormalizedExtension', 'TwoHandleCollarCompression'])
assert all(m in prior for m in ['ThreeHandleGeometry', 'ThreeHandleCollarDisplacement'])
assert 'LashofHandleContract' in prior and not any(m.endswith('.LashofHandleContract') for m in prior)
assert not any(m in prior for m in ['SampleHandleNormalizedExtension', 'FiniteGridHandleAssembly',
    'OriginalCubicalHandleBinding', 'OriginalCubicalTwoHandleBinding'])

# Current native/reference/flat source snapshots are not presented as a new
# source-to-cache reconstruction or acceptance of the whole historical library.
# Direct theorem sources remain exact-frozen; every actual old main object is
# matched to a precise prior frozen manifest, with path aliases disclosed.
file_list = subprocess.check_output(['rg', '--files', str(LEGACY / 'research'),
                                   str(ROOT / 'research/git_codex')], text=True).splitlines()
flat_index = {}
for name in file_list:
    if any(tag in name for tag in ['/candidate/', '/attempts/', '/development/', '/archive/', '/.lake/']):
        continue
    p = Path(name)
    if p.suffix == '.lean':
        flat_index.setdefault(p.stem, []).append(p)
source_roots = [LEGACY / 'stable435/formal', LEGACY / 'stable435/differential-geometry',
                *sorted((LEGACY / 'stable435/formal/.lake/packages').iterdir())]
tool_root = tool.parent.parent
pairs, direct_used = {}, {}
for module, selected in prior.items():
    physical = Path(selected).resolve(strict=True)
    object_sha = sha(physical)
    choices = [r for r in expected.get(module, []) if r['sha256'] == object_sha]
    assert choices, ('Unbound inherited main object', module, str(physical), object_sha)
    exact = [r for r in choices if Path(r['physical_object']).resolve() == physical]
    bank = (exact or choices)[0]
    pin(physical, bank['sha256'])
    if module in direct:
        row = direct[module]
        src = Path(row['source'])
        pin(src, row['source_sha256'])
        assert object_sha == row['object_sha256'], ('Direct object mismatch', module)
        source_role = 'EXACT_FROZEN_DIRECT_SOURCE_OBJECT_BYTES'
        direct_used[module] = dict(row, actual_selected_object=selected,
            actual_physical_object=str(physical), path_alias_from_prior=not bool(exact))
        aliases = []
    else:
        rel = module.replace('.', '/') + '.lean'
        candidates = []
        tag = '/.lake/build/lib/lean/'
        if tag in str(physical):
            candidates.append(Path(str(physical).split(tag)[0]) / rel)
        if physical.is_relative_to(tool_root / 'lib/lean'):
            candidates += [tool_root / 'src/lean' / rel, tool_root / 'src/lean/lake' / rel]
        if '.' in module or module in ['Init', 'Std', 'Lean', 'Lake', 'Mathlib', 'Qq',
                                      'Batteries', 'Plausible', 'LeanSearchClient', 'Aesop']:
            candidates += [root / rel for root in source_roots]
        else:
            candidates += flat_index.get(module, [])
        candidates = list(dict.fromkeys(p.resolve() for p in candidates if p.is_file()))
        assert candidates, ('Missing actual source snapshot', module, str(physical))
        if '.' not in module and module not in ['Init', 'Std', 'Lean', 'Lake', 'Mathlib', 'Qq',
                                                'Batteries', 'Plausible', 'LeanSearchClient', 'Aesop']:
            assert len({sha(p) for p in candidates}) == 1, ('Ambiguous flat source', module, candidates)
        src = candidates[0]
        pin(src)
        aliases = [str(p) for p in candidates[1:]]
        source_role = 'CURRENT_NATIVE_REFERENCE_OR_FLAT_SOURCE_SNAPSHOT_NOT_NEW_HISTORICAL_ACCEPTANCE'
    pairs[module] = {'source': str(src), 'source_sha256': sha(src), 'source_role': source_role,
                     'same_source_aliases': aliases, 'selected_object': selected,
                     'physical_object': str(physical), 'object_sha256': object_sha,
                     'exact_prior_manifest': bank['prior_manifest'],
                     'prior_physical_object': bank['physical_object'],
                     'exact_prior_realpath': bool(exact), 'prior_same_object_bytes': True}
save('inherited-source-object-pairs.json', pairs)
save('direct-source-object-provenance.json', direct_used)

reader = EV / 'AllOwned.input'
reader.write_text(''.join('import ' + m + '\n' for m in MODS) + 'import Lean\n' + r'''open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`ThreeHandleCollarRegions, `ThreeHandleInitialPatch,
   `ThreeHandleSeamGoodPosition, `ThreeHandleTwoStageExtension, `ThreeHandleNormalizedExtension]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let module := env.header.moduleNames[i.toNat]!
   if targets.contains module then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected target declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{module}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
#check @LashofThreeHandleInitialPatch.exists_initial_collar_patch
#check @LashofThreeHandleSeamGoodPosition.exists_extension_of_seam_avoidance
#check @LashofThreeHandleStages.exists_two_stage_handle_extension
#check @LashofThreeHandleNormalizedExtension.exists_normalized_sample_handle_extension
''')
for p in [*SOURCES, W / 'SOURCE_FREEZE.json', W / 'TARGET.md', W / 'PROOF_NOTES.md',
          W / 'template-provenance.json', Path(__file__), prior_input, reader, tool,
          EV / 'environment.json']:
    pin(p)
save('hashes-before.json', controls)
for module, src in zip(MODS, SOURCES):
    run(module, src, OBJ / (module + '.olean'))
audit = run('native-all-owned', reader)
actual, declarations = {}, []
for line in audit.splitlines():
    if line.startswith('LOAD\t'):
        _, module, selected = line.split('\t')
        assert module not in actual
        actual[module] = selected
    elif line.startswith('DECL\t'):
        _, module, name, internal, private, axioms = line.split('\t')
        declarations.append({'module': module, 'name': name,
                             'internal': internal == 'true', 'private': private == 'true',
                             'axioms': axioms})
assert set(actual) == set(prior) | set(MODS)
for module in MODS:
    assert actual[module] == str(OBJ / (module + '.olean'))
    assert any(d['module'] == module for d in declarations)
for module, selected in prior.items():
    assert actual[module] == selected, ('Inherited native selection changed', module)
assert len({d['name'] for d in declarations}) == len(declarations)
after = {path: sha(path) for path in controls}
save('hashes-after.json', after)
assert after == controls, 'Source/cache/control changed across fresh gate'
save('actual-loader.json', actual)
save('all-owned.json', declarations)
verification = {'status': 'AUTHOR_FRESH5_ALL_OWNED_PASS_PENDING_PEER',
    'recorded_utc': datetime.now(timezone.utc).isoformat(), 'tool_version': version,
    'sources': {str(p): sha(p) for p in SOURCES}, 'source_order': MODS,
    'source_lines': {p.stem: len(p.read_text().splitlines()) for p in SOURCES},
    'objects': {m: {'path': str(OBJ / (m + '.olean')), 'sha256': sha(OBJ / (m + '.olean'))} for m in MODS},
    'fresh_whole_sources': 5, 'source_diagnostics': 0,
    'all_owned': len(declarations),
    'owned_by_module': {m: sum(d['module'] == m for d in declarations) for m in MODS},
    'private': sum(d['private'] for d in declarations),
    'internal_including_private': sum(d['internal'] for d in declarations),
    'noninternal_nonprivate': sum(not d['internal'] and not d['private'] for d in declarations),
    'private_generated_included': True, 'only_standard_three_axioms': True,
    'strict_safety': True, 'own_prefix_initially_empty': True, 'target_fallback': False,
    'actual_loader_count': len(actual), 'inherited_exact_main_object_bytes': len(pairs),
    'inherited_exact_realpaths': sum(row['exact_prior_realpath'] for row in pairs.values()),
    'inherited_alias_paths_same_object_bytes': sum(not row['exact_prior_realpath'] for row in pairs.values()),
    'actual_old_sources_snapshotted': len(pairs), 'locked_source_object_control_files': len(controls),
    'all_hashes_fixed': True, 'prior_freeze_files_checked': freeze_counts,
    'geometry_author83_pending_peer': True, 'p2_template_only_no_p2_target_imported': True,
    'single_flat_contract_identity': True, 'old_proofs_rebuilt_or_recensused': False,
    'all_old_companions_rehashed': False, 'formal_prerequisites_all_accepted': False,
    'root_or_opposite_acceptance_claimed': False, 'same_original_f_h_tau_and_time': True,
    'whole_M1_inter_W_factorization_explicit': True, 'closureD2_in_W_explicit': True,
    'normalization_only_original_zero_vertex': True, 'whole_front_and_common_germ': True,
    'general_AgreeNear_reduction_or_model_grid_extension_claimed': False,
    'full_p3_B_S2_or_Poincare_proved': False, 'Git_commands': False, 'runs': runs}
save('verification.json', verification)
(W / 'verification.json').write_text(json.dumps(verification, indent=2) + '\n')
print(json.dumps({k: verification[k] for k in ['status', 'all_owned', 'owned_by_module', 'private',
    'actual_loader_count', 'inherited_alias_paths_same_object_bytes', 'locked_source_object_control_files']}, indent=2), flush=True)
