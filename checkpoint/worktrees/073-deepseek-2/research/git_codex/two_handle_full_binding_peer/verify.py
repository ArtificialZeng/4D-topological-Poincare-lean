"""NONAUTHOR independent empty fresh5/all-owned full p2 consumer review."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import subprocess
import time

W = Path(__file__).resolve().parent
B = W.parent
AUTHOR = B / 'two_handle_grid_assembly'
CHART = B / 'two_handle_chart_extension'
SOURCES = {
    'TwoHandleFixedFactorizationChartExtension': CHART / 'TwoHandleFixedFactorizationChartExtension.lean',
    'TwoHandleFixedChartIncomingExtension': CHART / 'TwoHandleFixedChartIncomingExtension.lean',
    'TwoHandleGridStage': AUTHOR / 'TwoHandleGridStage.lean',
    'TwoHandleFiniteGridAssembly': AUTHOR / 'TwoHandleFiniteGridAssembly.lean',
    'OriginalCubicalTwoHandleBinding': AUTHOR / 'OriginalCubicalTwoHandleBinding.lean',
}
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
controls = {}

def pin(p, expected=None):
    p = Path(p).resolve(strict=True)
    h = sha(p)
    assert expected is None or h == expected, str(p)
    assert str(p) not in controls or controls[str(p)] == h, str(p)
    controls[str(p)] = h
    return h

def check_freeze(folder):
    p = next((folder / n for n in ['FINAL_FREEZE.json', 'FINAL_REVIEW_FREEZE.json']
              if (folder / n).exists()), None)
    assert p is not None, folder
    pin(p)
    data = read(p)
    for name, value in data['files'].items():
        target = Path(name)
        if not target.is_absolute():
            target = folder / target
        pin(target, value['sha256'] if isinstance(value, dict) else value)
    return p

PEERS = [B / n for n in [
    'two_handle_model_self_compression_peer', 'two_handle_original_restoration_peer',
    'two_handle_finite_charts_peer', 'two_handle_stages_peer',
    'two_handle_compression_peer', 'finite_grid_handle_assembly_peer',
]]
freezes = [str(check_freeze(p)) for p in [AUTHOR, *PEERS]]
for p in SOURCES.values():
    pin(p)
    assert not any(token in p.read_text() for token in ['sorry', 'admit', 'axiom '])
pin(W / 'verify.py')
pin(W / 'SOURCE_FREEZE.json')
pin(W / 'SEMANTIC_REVIEW.md')
pin(AUTHOR / 'SOURCE_FREEZE.json')
assert read(AUTHOR / 'SOURCE_FREEZE.json')['sources'] == {str(p): sha(p) for p in SOURCES.values()}
assert read(W / 'SOURCE_FREEZE.json')['targets'] == {str(p): sha(p) for p in SOURCES.values()}

OUT = W / 'evidence'
OUT.mkdir(exist_ok=False)
OBJ = OUT / 'objects'
OBJ.mkdir()
cfg = read(AUTHOR / 'evidence/environment.json')
paths = [str(p / 'evidence/objects') for p in PEERS]
paths += cfg['LEAN_PATH'].split(':')
paths = list(dict.fromkeys(p for p in paths if
    not Path(p).is_relative_to(W) and not Path(p).is_relative_to(CHART) and not Path(p).is_relative_to(AUTHOR)))
assert all(not (Path(p) / (m + '.olean')).exists() for p in paths for m in SOURCES)
cfg.update(cwd=str(W), LEAN_PATH=':'.join([str(OBJ), *paths]),
           scope='NONAUTHOR independent fresh5 full actual p2 consumer; reviewer authored restoration2 prerequisite, none of target5; inherited peer-checked producers; '
                 'generic factorization remains author-only pending opposite review; '
                 'not full B/S2/Poincare or full historical dependency rebuild.')
(OUT / 'environment.json').write_text(json.dumps(cfg, indent=2) + '\n')
pin(OUT / 'environment.json')
TOOL = cfg['tool']
pin(TOOL)
env = os.environ.copy()
env.pop('LEAN_SYSROOT', None)
env.pop('LEAN_SRC_PATH', None)
env['LEAN_PATH'] = cfg['LEAN_PATH']
runs = []

def run(argv, name, body=None):
    start = time.monotonic()
    result = subprocess.run(argv, input=body, cwd=W, env=env, text=True,
                            capture_output=True, timeout=300)
    output = result.stdout + result.stderr
    log = OUT / name
    log.write_text(output)
    runs.append({'argv': argv, 'seconds': time.monotonic() - start,
                 'exit_code': result.returncode, 'log': str(log), 'sha256': sha(log)})
    assert result.returncode == 0, output[-5000:]
    return output

def loader(output):
    return dict(line.split('\t', 2)[1:] for line in output.splitlines()
                if line.startswith('LOAD\t'))

imports = ['TwoHandleModelSelfCompression', 'TwoHandleGermTransport',
           'TwoHandleNormalizedExtension', 'CubicalIncomingFaces', 'GridProcessing',
           'TwoHandleFiniteCharts', 'FiniteParameterFamilyPasting',
           'SubordinateCubicalGrid', 'OriginalCubicalTwoHandleRestoration']
prior_body = ''.join('import ' + m + '\n' for m in imports) + '''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
(OUT / 'prior-reader.txt').write_text(prior_body)
prior = loader(run([TOOL, '--stdin'], 'prior-loader.log', prior_body))
assert not set(prior).intersection(SOURCES)
assert all(m == 'LashofHandleContract' or not m.endswith('.LashofHandleContract') for m in prior)
old = {m: {'selected_object': p, 'physical_object': str(Path(p).resolve()),
           'sha256_before': sha(p)} for m, p in prior.items()}
author_old = read(AUTHOR / 'evidence/old-object-lock.json')
assert set(author_old) == set(old)
for m, row in old.items():
    expected = author_old[m]
    assert row['selected_object'] == expected['selected_object']
    assert row['physical_object'] == expected['physical_object']
    assert row['sha256_before'] == expected['sha256_before'] == expected['sha256_after']

# Bind selected main objects to the independently frozen inventories. A fresh
# peer target can be bound directly to that peer's frozen object artifact.
banks = [B / 'two_handle_finite_charts_peer/evidence/old-source-object-lock.json',
         B / 'two_handle_model_self_compression_peer/evidence/old-object-lock.json',
         B / 'two_handle_stages_peer/evidence/old-object-lock.json',
         B / 'finite_grid_handle_assembly_peer/evidence/prerequisite-pairs.json']
entries = []
for p in banks:
    pin(p)
    entries.append((str(p), read(p)))
unmatched = []
for m, row in old.items():
    h = row['sha256_before']
    match = next((name for name, bank in entries if m in bank and
                  h in [bank[m].get(k) for k in ['sha256_before', 'object_sha256_before', 'sha256']]), None)
    if match is None and controls.get(row['physical_object']) == h:
        match = 'exact object in independently checked prerequisite FINAL freeze'
    if match is None:
        unmatched.append(m)
    row['matches_frozen_inventory'] = match
(OUT / 'old-object-lock.json').write_text(json.dumps(old, indent=2) + '\n')
assert not unmatched, 'Unmatched inherited modules: ' + ', '.join(unmatched)
(OUT / 'hashes-before.json').write_text(json.dumps(controls, indent=2) + '\n')
for m, p in SOURCES.items():
    output = run([TOOL, '-DautoImplicit=false', '-DmaxHeartbeats=8000000',
                  '--root=' + str(p.parent), str(p), '-o', str(OBJ / (m + '.olean'))], m + '.log')
    assert output == '', output

body = ''.join('import ' + m + '\n' for m in SOURCES) + '''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[''' + ','.join('`' + m for m in SOURCES) + ''']
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check LashofTwoHandleGridAssembly.exists_model_family_extension
#print LashofOriginalCubicalTwoHandleBinding.cubicalIndexTwoHandle
#print axioms LashofOriginalCubicalTwoHandleBinding.cubicalIndexTwoHandle
'''
(OUT / 'audit-reader.txt').write_text(body)
output = run([TOOL, '--stdin'], 'all-owned.log', body)
actual = loader(output)
rows = [line.split('\t')[1:] for line in output.splitlines() if line.startswith('DECL\t')]
assert set(actual) == set(prior) | set(SOURCES)
for m in SOURCES:
    assert actual[m] == str(OBJ / (m + '.olean'))
    assert any(row[0] == m for row in rows)
for m, row in old.items():
    assert actual[m] == row['selected_object']
    row['sha256_after'] = sha(row['physical_object'])
    assert row['sha256_after'] == row['sha256_before'], m
for p, h in list(controls.items()):
    assert sha(p) == h, p
for p in [AUTHOR, *PEERS]:
    check_freeze(p)
(OUT / 'old-object-lock.json').write_text(json.dumps(old, indent=2) + '\n')
(OUT / 'actual-loader.json').write_text(json.dumps(actual, indent=2) + '\n')
(OUT / 'all-owned.json').write_text(json.dumps(rows, indent=2) + '\n')
(OUT / 'hashes-after.json').write_text(json.dumps(controls, indent=2) + '\n')
v = {'status': 'NONAUTHOR_INDEPENDENT_FRESH5_ALL_OWNED_PASS', 'pass': True,
     'reviewer_authored_targets': False, 'reviewer_authored_restoration2_and_earlier_grid_prerequisites': True,
     'claude_reciprocal_acceptance_claimed': False,
     'sources': {str(p): sha(p) for p in SOURCES.values()},
     'source_order': list(SOURCES), 'fresh_whole_sources': 5,
     'whole_source_zero_diagnostics': True, 'all_owned_count': len(rows),
     'per_module': {m: sum(row[0] == m for row in rows) for m in SOURCES},
     'public_count': sum(row[2] == 'false' and row[3] == 'false' for row in rows),
     'private_count': sum(row[3] == 'true' for row in rows),
     'standard_three_axioms_only': True, 'strict_safety': True,
     'tool_version': subprocess.check_output([TOOL, '--version'], text=True).strip(),
     'runs': runs, 'actual_loader_count': len(actual),
     'old_main_objects_rehashed_before_after': len(old),
     'controls_rehashed_before_after': len(controls),
     'inherited_objects_match_prior_frozen_inventory': True,
     'all_new_targets_exact_fresh_loaders': True,
     'prerequisite_freezes_checked': freezes,
     'old_dependency_closure_rebuilt': False,
     'generic_factorization_opposite_acceptance_pending': True,
     'p2_original_contract_has_no_model_extension_argument': True,
     'full_B_S2_Poincare_claimed': False,
     'finished_utc': datetime.datetime.now(datetime.timezone.utc).isoformat()}
(OUT / 'verification.json').write_text(json.dumps(v, indent=2) + '\n')
print(json.dumps({k: v[k] for k in ['status', 'all_owned_count', 'per_module',
                                 'actual_loader_count', 'controls_rehashed_before_after']}, indent=2))
