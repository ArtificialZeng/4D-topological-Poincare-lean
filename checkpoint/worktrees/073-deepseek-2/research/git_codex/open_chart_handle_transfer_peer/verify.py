"""NONAUTHOR independent empty-fresh2 actual partial-chart transfer review.
Reviewer authored earlier protected3, NOT targets2; distinct protected3 peer
objects reused. Old scope/acceptance is unchanged.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import os
import re
import subprocess
import time

W = Path(__file__).resolve().parent
B = W.parent
AUTHOR = B / 'open_chart_handle_transfer'
PEER = B / 'lashof_chart_handle_assembly_peer'
MODS = ['OpenChartLiftTransport', 'ChartProtectedHornAdjoining']
SOURCES = {m: AUTHOR / (m + '.lean') for m in MODS}
read = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
controls = {}


def pin(p, expected=None):
    p = Path(p).resolve(strict=True)
    h = sha(p)
    assert expected is None or h == expected, ('Hash mismatch', str(p))
    assert str(p) not in controls or controls[str(p)] == h
    controls[str(p)] = h


def freeze(folder, name):
    p = folder / name
    pin(p)
    for rel, row in read(p)['files'].items():
        target = Path(rel) if Path(rel).is_absolute() else folder / rel
        pin(target, row['sha256'] if isinstance(row, dict) else row)
    return str(p)


assert read(W / 'SOURCE_FREEZE.json')['sources'] == {str(p): sha(p) for p in SOURCES.values()}
for p in SOURCES.values():
    pin(p)
    assert not re.search(r'\b(sorry|admit|axiom)\b', p.read_text())
pin(PEER / 'FINAL_REVIEW_FREEZE.json',
    'efcc4dbf48f5a7bba1161ccb979a5bf3b752b50d1fa2e29012576a5b5b3f4d9e')
pin(AUTHOR / 'FINAL_FREEZE.json', '0f8ee54015562455acae4b0c38c98dbc5ed5ac24d0b306c70c76334221b7e2d9')
pin(AUTHOR / 'evidence/verification.json', '5d77ae0f736d83dab6f7cc11d21a92bf05f0285e3a886261d287f71cef6732f0')
prerequisite_freezes = [freeze(AUTHOR, 'FINAL_FREEZE.json'),freeze(PEER, 'FINAL_REVIEW_FREEZE.json')]
assert read(PEER / 'evidence/verification.json')['whole_source_zero_diagnostics']
assert read(PEER / 'evidence/verification.json')['standard_three_axioms_only']
bankfile = PEER / 'evidence/inherited-source-object-pairs.json'
pin(bankfile)
bank = read(bankfile)

# Extend the exact old bank with the three independently frozen peer targets.
for folder, sourcefreeze in [(PEER, PEER / 'SOURCE_FREEZE.json')]:
    mapping = read(sourcefreeze)['sources']
    loaded = read(folder / 'evidence/actual-loader.json')
    for s, digest in mapping.items():
        p = Path(s)
        m = p.stem
        selected = loaded[m]
        bank[m] = {'source': s, 'source_sha256': digest,
                   'selected_object': selected,
                   'physical_object': str(Path(selected).resolve(strict=True)),
                   'sha256_before': sha(selected),
                   'role': 'INHERITED_NONAUTHOR_PEER_TARGET'}

EV = W / 'evidence'
OBJ = EV / 'objects'
EV.mkdir(exist_ok=False)
OBJ.mkdir()
save = lambda n, d: (EV / n).write_text(json.dumps(d, indent=2) + '\n')
cfg = read(PEER / 'evidence/environment.json')
paths = [str(PEER / 'evidence/objects')]
paths += cfg['LEAN_PATH'].split(':')
paths = list(dict.fromkeys(p for p in paths if not Path(p).is_relative_to(W) and not Path(p).is_relative_to(AUTHOR)))
assert all(not (Path(p) / (m + '.olean')).exists() for p in paths for m in MODS)
cfg.update(cwd=str(W), LEAN_PATH=':'.join([str(OBJ), *paths]),
           scope='NONAUTHOR independent fresh2 actual partial-chart transport and original-ambient protected horns; '
                 'exact independent peer prerequisite objects; historical accepted/provisional roles unchanged; '
                 'reviewer earlier protected3 author uses distinct peer objects; no new chart geometry, B/S2/opposite acceptance',
           own_prefix_initially_empty=True, target_fallback=False)
save('environment.json', cfg)
env = {k: v for k, v in os.environ.items() if k in
       {'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
env['LEAN_PATH'] = cfg['LEAN_PATH']
env['PYTHONDONTWRITEBYTECODE'] = '1'
tool = Path(cfg['tool']).resolve(strict=True)
version = subprocess.check_output([str(tool), '--version'], env=env, text=True, timeout=30).strip()
assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
runs = []


def run(label, p, out=None):
    argv = [str(tool), '-DautoImplicit=false', '-DmaxHeartbeats=8000000']
    argv += ['--root=' + str(p.parent), str(p), '-o', str(out)] if out else ['--stdin']
    started = time.monotonic()
    r = subprocess.run(argv, cwd=W, env=env, input=None if out else p.read_text(),
                       text=True, capture_output=True, timeout=300)
    output = r.stdout + r.stderr
    log = EV / (label + '.log')
    log.write_text(output)
    runs.append({'label': label, 'argv': argv, 'exit_code': r.returncode,
                 'seconds': time.monotonic() - started, 'input_sha256': sha(p),
                 'log_sha256': sha(log),
                 'object_sha256': sha(out) if out and out.exists() else None})
    save('runs.json', runs)
    print(label, r.returncode, len(output.encode()), flush=True)
    assert r.returncode == 0 and not re.search(r'warning:|error:|sorryAx', output), output[-12000:]
    if out:
        assert output == ''
    return output


priorreader = EV / 'prior-reader.txt'
priorreader.write_text('''import ProtectedHornAdjoining
import NeighborhoodLiftTransport
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
''')
priorlog = run('prior-loader', priorreader)
prior = dict(l.split('\t')[1:] for l in priorlog.splitlines() if l.startswith('LOAD\t'))
assert not set(prior).intersection(MODS)
assert all(m == 'LashofHandleContract' or not m.endswith('.LashofHandleContract') for m in prior)
pairs = {}
for m, selected in prior.items():
    assert m in bank, ('Unbound old module', m)
    row = bank[m]
    physical = str(Path(selected).resolve(strict=True))
    assert physical == row['physical_object'], ('Changed inherited selection', m)
    pin(physical, row['sha256_before'])
    pin(row['source'], row['source_sha256'])
    pairs[m] = {**row, 'selected_object': selected,
                'provenance': str(PEER / 'FINAL_REVIEW_FREEZE.json') if m in
                    {'ProtectedSpatialSeparation', 'ProtectedHandleAdjoining', 'ProtectedHornAdjoining'} else str(bankfile),
                'old_source_main_snapshot_not_rebuilt_or_newly_accepted': True}
save('inherited-source-object-pairs.json', pairs)
authorpairsfile = AUTHOR / 'evidence/inherited-source-object-pairs.json'
pin(authorpairsfile)
authorpairs = read(authorpairsfile)
assert set(authorpairs) == set(pairs)
for m,row in pairs.items():
    for key in ['source','source_sha256','selected_object','physical_object','sha256_before']:
        assert row[key] == authorpairs[m][key], ('Author/peer old binding differs',m,key)
reader = EV / 'audit-reader.txt'
reader.write_text(''.join('import ' + m + '\n' for m in MODS) + '''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`OpenChartLiftTransport, `ChartProtectedHornAdjoining]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
#print LashofOpenChartTransfer.of_openPartialHomeomorph
#print LashofOpenChartTransfer.protected_horn_adjoining
#print LashofOpenChartHandles.horn_index_two
#print axioms LashofOpenChartHandles.horn_index_three
open Set Topology in
example :
    let c := OpenPartialHomeomorph.ofSet
      (Metric.ball (0 : LashofTwoHandleGeometry.Space) 2) Metric.isOpen_ball
    LashofNeighborhoodLiftTransport.NeighborhoodLiftOn
      LashofTwoHandleGeometry.Space LashofTwoHandleGeometry.Space
      (c '' LashofTwoHandleGeometry.core) (c '' LashofTwoHandleGeometry.attaching) := by
  apply LashofOpenChartHandles.index_two
  intro x hx
  change dist x 0 < 2
  rw [dist_zero_right, Prod.norm_def]
  exact (max_le hx.1 hx.2).trans_lt (by norm_num)

''')
for p in [W / 'SOURCE_FREEZE.json', W / 'REVIEW_TARGET.md', W / 'SEMANTIC_REVIEW.md',
          Path(__file__), tool, EV / 'environment.json', priorreader, reader]:
    pin(p)
save('hashes-before.json', controls)
for m, p in SOURCES.items():
    run(m, p, OBJ / (m + '.olean'))
audit = run('native-all-owned', reader)
actual, decls = {}, []
for line in audit.splitlines():
    if line.startswith('LOAD\t'):
        _, m, p = line.split('\t')
        assert m not in actual
        actual[m] = p
    elif line.startswith('DECL\t'):
        _, m, n, internal, private, axs = line.split('\t')
        decls.append({'module': m, 'name': n, 'internal': internal == 'true',
                      'private': private == 'true', 'axioms': axs})
assert set(actual) == set(prior) | set(MODS)
for m in MODS:
    assert actual[m] == str(OBJ / (m + '.olean'))
for m, p in prior.items():
    assert actual[m] == p
assert len({d['name'] for d in decls}) == len(decls)
counts = {m: sum(d['module'] == m for d in decls) for m in MODS}
assert all(counts.values())
after = {p: sha(p) for p in controls}
save('hashes-after.json', after)
assert after == controls
save('actual-loader.json', actual)
save('all-owned.json', decls)
v = {'status': 'NONAUTHOR_INDEPENDENT_FRESH2_ALL_OWNED_PASS',
     'finished_utc': datetime.now(timezone.utc).isoformat(),
     'sources': {str(p): sha(p) for p in SOURCES.values()}, 'source_order': MODS,
     'source_lines': sum(len(p.read_text().splitlines()) for p in SOURCES.values()),
     'fresh_whole_sources': 2, 'whole_source_zero_diagnostics': True,
     'tool_version': version, 'all_owned_count': len(decls), 'per_module': counts,
     'ordinary_public': sum(not d['internal'] and not d['private'] for d in decls),
     'private': sum(d['private'] for d in decls),
     'internal_including_private': sum(d['internal'] for d in decls),
     'standard_three_axioms_only': True, 'strict_safety': True,
     'all_private_generated_included': True, 'actual_loader_count': len(actual),
     'old_source_main_pairs': len(pairs), 'hash_controls': len(controls),
     'all_old_exact_match_prior_frozen_bank': True, 'all_hashes_fixed': True,
     'own_prefix_initially_empty': True, 'target_fallback': False,
     'old_dependency_closure_rebuilt': False, 'prerequisite_freezes': prerequisite_freezes,
     'all_new_prerequisite_targets_from_nonauthor_peer': True,
     'partial_chart_nonuniv_ball_example_checked': True,
     'reviewer_role': 'not either target author; earlier protected3 and parameter/geometry author, distinct protected3 peer objects reused',
     'target_source_author_final_fully_checked': True,
     'author_prior_source_main_bindings_exactly_reproduced': True,
     'new_fresh_object_hashes': {m: sha(OBJ/(m+'.olean')) for m in MODS},
     'same_literal_object_hashes_as_author': {m: sha(OBJ/(m+'.olean')) == sha(AUTHOR/'evidence/objects'/(m+'.olean')) for m in MODS},
     'historical_factorization_and_sample_acceptance_limits_unchanged': True,
     'full_B_S2_Poincare_claimed': False, 'opposite_engineer_acceptance_claimed': False,
     'runs': runs}
save('verification.json', v)
print(json.dumps({k: v[k] for k in ['status', 'all_owned_count', 'per_module',
                                   'actual_loader_count', 'hash_controls']}, indent=2), flush=True)
