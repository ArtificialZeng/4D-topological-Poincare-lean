"""Internal nonauthor actual p3 model2 whole-source fresh gate, no target fallback."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

W = Path(__file__).resolve().parent
AUTHOR = W.parent / 'three_handle_model_self_compression'
GP = W.parent / 'three_handle_geometry_compression_peer'
REG = W.parent / 'three_handle_initial_and_stages'
MODS = ['ThreeHandleModelWindow', 'ThreeHandleModelSelfCompression']
SOURCES = [AUTHOR / (m + '.lean') for m in MODS]
EV, OBJ = W / 'evidence', W / 'evidence/objects'
read = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert not EV.exists(), 'Never overwrite independent gate evidence'
assert read(W / 'SOURCE_LOCK.json')['targets'] == {str(p): sha(p) for p in SOURCES}
controls = {}


def pin(path, expected=None):
    p = Path(path).resolve(strict=True)
    actual = sha(p)
    assert expected is None or actual == expected, ('Frozen input mismatch', str(p), actual, expected)
    assert str(p) not in controls or controls[str(p)] == actual
    controls[str(p)] = actual


def freeze(folder, name):
    manifest = folder / name
    pin(manifest)
    data = read(manifest)
    for rel, row in data['files'].items():
        path = Path(rel)
        path = path if path.is_absolute() else folder / path
        pin(path, row['sha256'] if isinstance(row, dict) else row)
    return len(data['files'])


pin(AUTHOR / 'FINAL_FREEZE.json', 'ccd90b67024356306f54323237b65df2469b0e0c7a15489f5b6ac441ce71b05a')
pin(AUTHOR / 'evidence/verification.json', '3528cb28dbe8c10e76eb3b9a7dfe3cad9d1fc502da9f8c9cb322c7dbc729efa1')
freeze_counts = {str(p): freeze(p, n) for p, n in [
    (AUTHOR, 'FINAL_FREEZE.json'), (GP, 'FINAL_REVIEW_FREEZE.json'), (REG, 'FINAL_FREEZE.json')]}
av = read(AUTHOR / 'evidence/verification.json')
assert av['pass'] and av['geometry_from_nonauthor_peer']
assert av['sources'] == read(AUTHOR / 'SOURCE_FREEZE.json')['sources']
assert av['all_owned_count'] == 44  # author receipt only, independently measured below
old_bank = read(AUTHOR / 'evidence/old-object-lock.json')
source_bank = read(GP / 'evidence/old-source-object-lock.json')
direct = read(AUTHOR / 'evidence/direct-source-object-provenance.json')
for p in [AUTHOR / 'evidence/old-object-lock.json', GP / 'evidence/old-source-object-lock.json',
          AUTHOR / 'evidence/direct-source-object-provenance.json']:
    pin(p)

cfg = read(AUTHOR / 'evidence/environment.json')
paths = [Path(p) for p in cfg['LEAN_PATH'].split(':')
         if not Path(p).is_relative_to(AUTHOR) and '/development' not in p]
assert all(p.is_dir() for p in paths)
assert all(not (p / (m + '.olean')).exists() for p in paths for m in MODS)
assert not any('/development/' in str(p) for p in paths), 'No development cache required by this small target closure'
EV.mkdir()
OBJ.mkdir()
assert not list(OBJ.iterdir())
cfg.update(cwd=str(W), LEAN_PATH=':'.join(map(str, [OBJ, *paths])),
    scope='NONAUTHOR independent fresh2 model/window; reviewer-authored Regions prior disclosed; old closure read-only',
    own_prefix_initially_empty=True, author_target_fallback=False,
    reviewer_authored_targets=False, reviewer_authored_regions_prerequisite=True,
    root_or_opposite_acceptance_claimed=False)
save = lambda name, obj: (EV / name).write_text(json.dumps(obj, indent=2) + '\n')
save('environment.json', cfg)
env = {k: v for k, v in os.environ.items() if k in {
    'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
env.update(LEAN_PATH=cfg['LEAN_PATH'], PYTHONDONTWRITEBYTECODE='1')
tool = Path(cfg['tool']).resolve(strict=True)
version = subprocess.check_output([str(tool), '--version'], env=env, text=True, timeout=30).strip()
assert version == 'Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
runs = []


def run(label, source, output=None):
    command = [str(tool), '-DautoImplicit=false', '-DmaxHeartbeats=4000000']
    command += ['--root=' + str(AUTHOR), str(source), '-o', str(output)] if output else ['--stdin']
    started = time.monotonic()
    proc = subprocess.run(command, cwd=W, env=env, input=None if output else source.read_text(),
                          text=True, capture_output=True, timeout=300)
    result = proc.stdout + proc.stderr
    (EV / (label + '.log')).write_text(result)
    runs.append({'label': label, 'command': command, 'exit_code': proc.returncode,
        'seconds': time.monotonic() - started, 'input_sha256': sha(source),
        'log_sha256': sha(EV / (label + '.log')),
        'object_sha256': sha(output) if output and output.exists() else None})
    save('runs.json', runs)
    print(label, proc.returncode, len(result.encode()), flush=True)
    assert proc.returncode == 0 and not re.search(r'warning:|error:|sorryAx', result), result[-12000:]
    if output:
        assert not result
    return result


prior_input = EV / 'PriorLoader.input'
prior_input.write_text('''import ThreeHandleCollarRegions
import DifferentialGeometry.Topology.ClosedBall.RadialCompression
import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
log = run('prior-loader', prior_input)
prior = dict(line.split('\t')[1:] for line in log.splitlines() if line.startswith('LOAD\t'))
assert not any(m in prior for m in MODS)
assert all(prior[m] == str(GP / 'evidence/objects' / (m + '.olean'))
           for m in ['ThreeHandleGeometry', 'ThreeHandleCollarDisplacement'])
assert prior['ThreeHandleCollarRegions'] == str(REG / 'evidence/objects/ThreeHandleCollarRegions.olean')
assert not any(m in prior for m in ['ThreeHandleCollarCompression', 'ThreeHandleInitialPatch',
    'ThreeHandleSeamGoodPosition', 'ThreeHandleTwoStageExtension', 'ThreeHandleNormalizedExtension',
    'TwoHandleGeometry', 'TwoHandleModelWindow', 'TwoHandleModelSelfCompression', 'FiniteGridHandleAssembly'])
assert 'LashofHandleContract' in prior and not any(m.endswith('.LashofHandleContract') for m in prior)
assert set(prior) == set(old_bank)
pairs = {}
for module, selected in prior.items():
    physical = Path(selected).resolve(strict=True)
    row = old_bank[module]
    assert physical == Path(row['physical_object']).resolve()
    pin(physical, row['sha256_before'])
    if module in direct:
        srcrow = direct[module]
        source = Path(srcrow['source'])
        pin(source, srcrow['source_sha256'])
        assert sha(physical) == srcrow['object_sha256']
        source_role = 'EXACT_AUTHOR_FROZEN_DIRECT_SOURCE_OBJECT'
        source_provenance = str(AUTHOR / 'evidence/direct-source-object-provenance.json')
    else:
        srcrow = source_bank[module]
        source = Path(srcrow['source'])
        pin(source, srcrow['source_sha256'])
        assert sha(physical) == srcrow['object_sha256_before']
        source_role = 'EXACT_PRIOR_FROZEN_SOURCE_CACHE_SNAPSHOT_NO_NEW_HISTORICAL_REVIEW'
        source_provenance = str(GP / 'evidence/old-source-object-lock.json')
    pairs[module] = {'source': str(source), 'source_sha256': sha(source), 'source_role': source_role,
        'selected_object': selected, 'physical_object': str(physical), 'object_sha256': sha(physical),
        'exact_author_old_object_manifest': str(AUTHOR / 'evidence/old-object-lock.json'),
        'source_provenance': source_provenance, 'prior_role': row['role']}
save('inherited-source-object-pairs.json', pairs)
save('direct-source-object-provenance.json', direct)
reader = EV / 'AllOwned.input'
reader.write_text('''import ThreeHandleModelWindow
import ThreeHandleModelSelfCompression
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`ThreeHandleModelWindow, `ThreeHandleModelSelfCompression]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected target {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected target axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check @LashofThreeHandleModelWindow.W₀
#check @LashofThreeHandleModelWindow.closure_D₂_subset_W₀
#check @LashofThreeHandleModelWindow.closure_W₀_subset_collar
#check @LashofThreeHandleModelWindow.isCompact_closure_W₀
#check @LashofThreeHandleModelSelfCompression.exists_model_window_self_compression
''')
for p in [*SOURCES, Path(__file__), W / 'SOURCE_LOCK.json', W / 'TARGET.md', W / 'SEMANTIC_REVIEW.md',
          prior_input, reader, tool, EV / 'environment.json']:
    pin(p)
save('hashes-before.json', controls)
for module, source in zip(MODS, SOURCES):
    run(module, source, OBJ / (module + '.olean'))
audit = run('native-all-owned', reader)
actual, declarations = {}, []
for line in audit.splitlines():
    if line.startswith('LOAD\t'):
        _, module, selected = line.split('\t')
        assert module not in actual
        actual[module] = selected
    elif line.startswith('DECL\t'):
        _, module, name, internal, private, axioms = line.split('\t')
        declarations.append({'module': module, 'name': name, 'internal': internal == 'true',
                             'private': private == 'true', 'axioms': axioms})
assert set(actual) == set(prior) | set(MODS)
for module in MODS:
    assert actual[module] == str(OBJ / (module + '.olean'))
    assert any(d['module'] == module for d in declarations)
for module, path in prior.items():
    assert actual[module] == path
assert len({d['name'] for d in declarations}) == len(declarations)
after = {p: sha(p) for p in controls}
save('hashes-after.json', after)
assert after == controls
save('actual-loader.json', actual)
save('all-owned.json', declarations)
v = {'status': 'NONAUTHOR_FRESH2_ALL_OWNED_PASS', 'pass': True,
    'recorded_utc': datetime.now(timezone.utc).isoformat(), 'reviewer_authored_targets': False,
    'reviewer_authored_regions_prerequisite': True,
    'reviewer_authored_p3_collar_compression_not_imported': True,
    'sources': {str(p): sha(p) for p in SOURCES}, 'source_order': MODS,
    'source_lines': {p.stem: len(p.read_text().splitlines()) for p in SOURCES},
    'tool_version': version, 'fresh_whole_sources': 2, 'source_diagnostics': 0,
    'all_owned': len(declarations),
    'owned_by_module': {m: sum(d['module'] == m for d in declarations) for m in MODS},
    'private': sum(d['private'] for d in declarations),
    'internal_including_private': sum(d['internal'] for d in declarations),
    'noninternal_nonprivate': sum(not d['internal'] and not d['private'] for d in declarations),
    'private_generated_included': True, 'std3_only': True, 'strict_safety': True,
    'own_prefix_initially_empty': True, 'author_or_development_target_fallback': False,
    'objects': {m: {'path': str(OBJ / (m + '.olean')), 'sha256': sha(OBJ / (m + '.olean'))} for m in MODS},
    'objects_equal_author': {m: sha(OBJ / (m + '.olean')) == av['new_object_sha256'][m] for m in MODS},
    'actual_loader_count': len(actual), 'old_source_main_object_pairs': len(pairs),
    'locked_source_object_control_files': len(controls), 'all_hashes_fixed': True,
    'frozen_prior_artifact_counts': freeze_counts, 'geometry_q_from_nonauthor_peer': True,
    'regions_author5_not_newly_accepted': True, 'single_flat_contract_identity': True,
    'whole_old_dependency_closure_rebuilt_or_reviewed': False, 'all_old_companions_rehashed': False,
    'consumer_development_not_a_gate_prerequisite': True,
    'full_p3_B_S2_Poincare_claimed': False, 'root_or_opposite_acceptance_claimed': False,
    'Git_commands': False, 'runs': runs}
save('verification.json', v)
(W / 'verification.json').write_text(json.dumps(v, indent=2) + '\n')
print(json.dumps({k: v[k] for k in ['status', 'all_owned', 'owned_by_module', 'private',
    'actual_loader_count', 'old_source_main_object_pairs', 'locked_source_object_control_files']}, indent=2), flush=True)
