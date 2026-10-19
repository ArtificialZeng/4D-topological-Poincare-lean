"""NONAUTHOR fresh3/all-owned actual ambient norm/derived-chart review.
Reviewer authored no target and is author of a separate open-chart transfer
consumer plus older Union prerequisite. Reused radial2 are NOT fresh.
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
AUTHOR = B / 'lashof_norm_chart_bridge'
PEER = B / 'handle_neighborhood_lifting_peer'
LEGACY = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
CANON = LEGACY / 'research/terminal_codex_wave_20261018/proper_flow_review/resume-007'
MODS = ['AmbientNormChange', 'PhysicalNormCharts', 'DerivedChartNormBridge']
REFS = ['DifferentialGeometry.Topology.LocalDegree.SphereSuspension.RadialExtension',
        'DifferentialGeometry.Topology.Homeomorph.SphereExtension']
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


# Bind the author's whole immutable final, not merely its successful claim.
author_final = AUTHOR / 'FINAL_FREEZE.json'
pin(author_final, 'f5c87e421e704b826ab07ddafaa8114aee7191a7c184bac3cee6fd2526a11b79')
for rel, row in read(author_final)['files'].items():
    pin(AUTHOR / rel, row['sha256'] if isinstance(row, dict) else row)
pin(AUTHOR / 'evidence/verification.json',
    'c82b5ea006c0cc0e7144b3f14cf4cd9bc52df917ef694bb72d29e53ad1c5b40b')

manifest = PEER / 'FINAL_REVIEW_FREEZE.json'
pin(manifest)
for rel, row in read(manifest)['files'].items():
    pin(PEER / rel, row['sha256'] if isinstance(row, dict) else row)
assert read(W / 'SOURCE_FREEZE.json')['sources'] == {str(p): sha(p) for p in SOURCES.values()}
for p in SOURCES.values():
    pin(p)
    assert not re.search(r'\b(sorry|admit|axiom)\b', p.read_text())
bankfile = PEER / 'evidence/inherited-source-object-pairs.json'
pin(bankfile)
bank = read(bankfile)
peerloaded = read(PEER / 'evidence/actual-loader.json')
for s, digest in read(PEER / 'SOURCE_FREEZE.json')['sources'].items():
    m = Path(s).stem
    selected = peerloaded[m]
    bank[m] = {'source': s, 'source_sha256': digest, 'selected_object': selected,
               'physical_object': str(Path(selected).resolve(strict=True)),
               'sha256_before': sha(selected), 'role': 'REUSED_EXACT_NONAUTHOR_PEER6_OBJECT'}

# Only these TWO old reference modules are admitted from the canonical index.
# The complete 70k historical artifact tree is NOT rehashed or reaccepted.
receipt = read(CANON / 'root-acceptance.json')
assert receipt['status'] == 'ROOT_ACCEPTED'
pin(CANON / 'root-acceptance.json')
pin(CANON / 'canonical-verification.json', receipt['canonical_verification_sha256'])
for name in ['canonical-actual-loader.json', 'canonical-unchanged-inputs.json']:
    pin(CANON / name)
native = read(CANON / 'canonical-actual-loader.json')
native_source_hashes = read(CANON / 'canonical-unchanged-inputs.json')
for m in REFS:
    row = native[m]
    source = LEGACY / 'stable435/differential-geometry' / Path(m.replace('.', '/')).with_suffix('.lean')
    assert str(source) in native_source_hashes
    pin(source, native_source_hashes[str(source)])
    pin(row['physical_object'], row['sha256'])
    bank[m] = {'source': str(source), 'source_sha256': native_source_hashes[str(source)],
               'selected_object': row['selected_path'], 'physical_object': row['physical_object'],
               'sha256_before': row['sha256'],
               'role': 'REUSED_ACCEPTED_CANONICAL_REFERENCE_SOURCE_MAIN_NOT_FRESH'}

EV, OBJ = W / 'evidence', W / 'evidence/objects'
EV.mkdir(exist_ok=False)
OBJ.mkdir()
save = lambda n, d: (EV / n).write_text(json.dumps(d, indent=2) + '\n')
cfg = read(PEER / 'evidence/environment.json')
paths = [p for p in cfg['LEAN_PATH'].split(':') if not any(
    Path(p).is_relative_to(q) for q in [W, AUTHOR])]
assert all(not (Path(p) / (m + '.olean')).exists() for p in paths for m in MODS)
cfg.update(cwd=str(W), LEAN_PATH=':'.join([str(OBJ), *paths]),
           scope='NONAUTHOR fresh3 ambient norm-pair and actual derived open charts; reference radial2 cached '
                 'exact accepted native source/main reused and all-owned audited, not freshly rebuilt; '
                 'single flat identity/raw accepted derived charts retained; no B/S2/Poincare claim',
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
                 'log_sha256': sha(log), 'object_sha256': sha(out) if out and out.exists() else None})
    save('runs.json', runs)
    print(label, r.returncode, len(output.encode()), flush=True)
    assert r.returncode == 0 and not re.search(r'warning:|error:|sorryAx', output), output[-12000:]
    if out:
        assert output == ''
    return output


priorreader = EV / 'prior-reader.txt'
priorreader.write_text('''import DifferentialGeometry.Topology.Homeomorph.SphereExtension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import PhysicalCoreCompression
import CompressedProtectedChart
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
assert not any(m.endswith('.CompressedProtectedChart') for m in prior)
pairs = {}
for m, selected in prior.items():
    assert m in bank, ('Unbound old module', m)
    row = bank[m]
    physical = str(Path(selected).resolve(strict=True))
    assert physical == row['physical_object'], ('Changed inherited selection', m)
    pin(physical, row['sha256_before'])
    pin(row['source'], row['source_sha256'])
    pairs[m] = {**row, 'selected_object': selected,
                'provenance': str(CANON) if m in REFS else str(PEER),
                'old_source_main_snapshot_not_rebuilt_or_newly_accepted': True}
author_pairs = read(AUTHOR / 'evidence/inherited-source-object-pairs.json')
assert set(author_pairs) == set(pairs)
for m, row in pairs.items():
    old = author_pairs[m]
    for key in ['source', 'source_sha256', 'physical_object', 'sha256_before']:
        assert row[key] == old[key], ('Changed author binding', m, key)
save('inherited-source-object-pairs.json', pairs)
reader = EV / 'audit-reader.txt'
targets = MODS + REFS
reader.write_text(''.join('import ' + m + '\n' for m in MODS) + '''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[''' + ','.join('`' + m for m in targets) + ''']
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
#print LashofNormChartBridge.normChange
#print LashofNormChartBridge.exists_round_protected_expanded_chart
#print LashofNormChartBridge.exists_one_protected_expanded_chart
#print axioms LashofNormChartBridge.exists_one_protected_expanded_chart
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
counts = {m: sum(d['module'] == m for d in decls) for m in targets}
assert all(counts.values())
after = {p: sha(p) for p in controls}
save('hashes-after.json', after)
assert after == controls
save('actual-loader.json', actual)
save('all-owned.json', decls)
fresh = [d for d in decls if d['module'] in MODS]
v = {'status': 'NONAUTHOR_FRESH3_ALL_OWNED_PASS',
     'finished_utc': datetime.now(timezone.utc).isoformat(),
     'sources': {str(p): sha(p) for p in SOURCES.values()}, 'source_order': MODS,
     'source_lines': sum(len(p.read_text().splitlines()) for p in SOURCES.values()),
     'fresh_whole_sources': 3, 'whole_source_zero_diagnostics': True,
     'tool_version': version, 'all_owned_fresh_count': len(fresh),
     'all_owned_cached_reference_count': len(decls) - len(fresh), 'per_module': counts,
     'fresh_ordinary_public': sum(not d['internal'] and not d['private'] for d in fresh),
     'fresh_private': sum(d['private'] for d in fresh),
     'fresh_internal_including_private': sum(d['internal'] for d in fresh),
     'standard_three_axioms_only': True, 'strict_safety': True,
     'all_private_generated_included': True, 'actual_loader_count': len(actual),
     'old_source_main_pairs': len(pairs), 'hash_controls': len(controls),
     'all_old_exact_match_prior_frozen_bank': True, 'all_hashes_fixed': True,
     'own_prefix_initially_empty': True, 'target_fallback': False,
     'old_dependency_closure_rebuilt': False, 'cached_radial_two_not_freshly_rebuilt': True,
     'cached_radial_two_bound_to_accepted_native_source_main_index': True,
     'single_flat_contract_and_derived_chart_identity': True,
     'source_and_object_selections_exact_match_author': True,
     'author_final_checked_sha256': sha(author_final),
     'reviewer_role': 'nonauthor of all three targets; author of separate open-chart transfer consumer and prior Union, inherited peer-bound dependencies only',
     'historical_factorization_and_sample_acceptance_limits_unchanged': True,
     'full_B_S2_Poincare_claimed': False, 'opposite_engineer_acceptance_claimed': False,
     'runs': runs}
save('verification.json', v)
print(json.dumps({k: v[k] for k in ['status', 'all_owned_fresh_count', 'all_owned_cached_reference_count',
                                   'per_module', 'actual_loader_count', 'hash_controls']}, indent=2), flush=True)
