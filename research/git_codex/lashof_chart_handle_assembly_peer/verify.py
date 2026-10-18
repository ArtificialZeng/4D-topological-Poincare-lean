"""NONAUTHOR fresh3/all-owned review. Reviewer authored prior Union only.
All three target bodies are unchanged, authored by geometry_replacement.
Use the independently frozen spatial-gluing/Union peer, not author objects.
No old library closure rebuild or opposite-engineer acceptance is claimed.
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
AUTHOR = B / 'lashof_chart_handle_assembly'
PEER = B / 'handle_neighborhood_lifting_peer'
SPATIAL = B / 'regular_family_spatial_limit_peer'
MODS = ['ProtectedSpatialSeparation', 'ProtectedHandleAdjoining', 'ProtectedHornAdjoining']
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


def freeze(folder, name, expected=None):
    p = folder / name
    pin(p, expected)
    for rel, row in read(p)['files'].items():
        target = Path(rel) if Path(rel).is_absolute() else folder / rel
        pin(target, row['sha256'] if isinstance(row, dict) else row)
    return str(p)


assert read(W / 'SOURCE_FREEZE.json')['sources'] == {str(p): sha(p) for p in SOURCES.values()}
for p in SOURCES.values():
    pin(p)
    assert not re.search(r'\b(sorry|admit|axiom)\b', p.read_text())
author_final = freeze(AUTHOR, 'FINAL_FREEZE.json',
    '3c284de2729e3be1e34d6e68cc9d1b29437ced7f87b00eed2c7464a7676234a0')
pin(AUTHOR / 'evidence/verification.json',
    'a9292263fd8f7672885894c11c2ef6693097c31fb705911200436f544dd1eaea')
prerequisite_freezes = [freeze(PEER, 'FINAL_REVIEW_FREEZE.json'),
    freeze(SPATIAL, 'FINAL_REVIEW_FREEZE.json',
    '4aa39627c63d4685b7a3c08f7cdd69ba42d09a4d261a078f870539256cda1027')]
assert read(SPATIAL / 'evidence/verification.json')['whole_source_zero_diagnostics']
assert read(SPATIAL / 'evidence/verification.json')['standard_three_axioms_only']
bankfile = PEER / 'evidence/inherited-source-object-pairs.json'
pin(bankfile)
bank = read(bankfile)

# Extend the inherited bank with the exact fresh peer6 objects, and with the
# exact independently frozen spatial-pasting objects. Historical roles are unchanged.
for folder, sourcefreeze in [(PEER, PEER / 'SOURCE_FREEZE.json'),
                             (SPATIAL, SPATIAL / 'SOURCE_FREEZE.json')]:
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
                   'role': ('INHERITED_NONAUTHOR_PEER_TARGET' if folder == PEER else
                            'INHERITED_SPATIAL_NONAUTHOR_PEER_TARGET')}

EV = W / 'evidence'
OBJ = EV / 'objects'
EV.mkdir(exist_ok=False)
OBJ.mkdir()
save = lambda n, d: (EV / n).write_text(json.dumps(d, indent=2) + '\n')
cfg = read(PEER / 'evidence/environment.json')
paths = [str(SPATIAL / 'evidence/objects')]
paths += cfg['LEAN_PATH'].split(':')
paths = list(dict.fromkeys(p for p in paths if not any(
    Path(p).is_relative_to(q) for q in [W, AUTHOR, B / 'regular_family_spatial_limit'])))
assert all(not (Path(p) / (m + '.olean')).exists() for p in paths for m in MODS)
cfg.update(cwd=str(W), LEAN_PATH=':'.join([str(OBJ), *paths]),
           scope='NONAUTHOR fresh3 actual protected physical spatial/horn adjoining; reviewer authored Union prerequisite only, '
                 'now reused from independent spatial peer; old accepted/provisional boundaries unchanged; '
                 'no derived-chart instantiation, local A/formal realization, top4 omission, full B or S2 claim',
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
    argv += ['--root=' + str(AUTHOR), str(p), '-o', str(out)] if out else ['--stdin']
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
priorreader.write_text('''import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sets.Opens
import NeighborhoodHandleLifting
import RegularFamilyUnion
import HornHandleTransport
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
                'provenance': str(bankfile) if m not in
                    {'RegularFamilySpatialGluing', 'RegularFamilyUnion'} else str(SPATIAL / 'FINAL_REVIEW_FREEZE.json'),
                'old_source_main_snapshot_not_rebuilt_or_newly_accepted': True}
# Exact comparison with the author loader bank: only the two spatial target
# selections may change, and each now binds to its separate frozen peer.
author_pairs = read(AUTHOR / 'evidence/inherited-source-object-pairs.json')
assert set(pairs) == set(author_pairs)
selection_changes = {}
for m, row in pairs.items():
    old = author_pairs[m]
    assert row['source'] == old['source'] and row['source_sha256'] == old['source_sha256'], m
    if row['physical_object'] != old['physical_object'] or row['sha256_before'] != old['sha256_before']:
        assert m in {'RegularFamilySpatialGluing', 'RegularFamilyUnion'}, m
        assert Path(row['physical_object']).parent == SPATIAL / 'evidence/objects'
        selection_changes[m] = {'author': old, 'independent_review': row}
assert set(selection_changes) == {'RegularFamilySpatialGluing', 'RegularFamilyUnion'}
save('prerequisite-selection-changes.json', selection_changes)
save('inherited-source-object-pairs.json', pairs)
reader = EV / 'audit-reader.txt'
reader.write_text(''.join('import ' + m + '\n' for m in MODS) + '''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`ProtectedSpatialSeparation, `ProtectedHandleAdjoining, `ProtectedHornAdjoining]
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
#print LashofChartHandleAssembly.ProtectedAdjoiningOn
#print LashofChartHandleAssembly.ProtectedHornAdjoiningOn
#print LashofChartHandleAssembly.horn_index_two
#print axioms LashofChartHandleAssembly.horn_index_three
''')
for p in [W / 'SOURCE_FREEZE.json', W / 'PRE_REVIEW.md',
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
v = {'status': 'NONAUTHOR_FRESH3_ALL_OWNED_PASS',
     'finished_utc': datetime.now(timezone.utc).isoformat(),
     'sources': {str(p): sha(p) for p in SOURCES.values()}, 'source_order': MODS,
     'source_lines': sum(len(p.read_text().splitlines()) for p in SOURCES.values()),
     'fresh_whole_sources': 3, 'whole_source_zero_diagnostics': True,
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
     'author_final_checked': author_final,
     'spatial_pasting_independent_peer_reused': True,
     'reviewer_role': 'NONAUTHOR of three target sources; AUTHOR of Union prerequisite, independently peer-reviewed',
     'prerequisite_selection_changes': sorted(selection_changes),
     'source_main_matches_author_except_two_exact_peer_replacements': True,
     'historical_factorization_and_sample_acceptance_limits_unchanged': True,
     'full_B_S2_Poincare_claimed': False, 'opposite_engineer_acceptance_claimed': False,
     'runs': runs}
save('verification.json', v)
print(json.dumps({k: v[k] for k in ['status', 'all_owned_count', 'per_module',
                                   'actual_loader_count', 'hash_controls']}, indent=2), flush=True)
