"""Independent fresh3 / native all-owned review of immutable assembly sources.

Only this review directory is written. Old mathematical sources and caches are
read-only inherited prerequisites, with their actual pending acceptance scopes.
No author/development copy of the three targets can occur in LEAN_PATH.
"""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

W = Path(__file__).resolve().parent
BASE, ROOT = W.parent, W.parents[2]
A = BASE / 'finite_grid_handle_assembly'
EV, OBJ = W / 'evidence', W / 'evidence/objects'
MODS = ['GridProcessing', 'GridStage', 'FiniteGridHandleAssembly']
read = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
LOCAL = read(ROOT / 'coord/LOCAL_ENVIRONMENT.json')
OLD = Path(LOCAL['legacy_root'])
assert not EV.exists(), 'Retain all failed attempts; use a genuinely absent fresh prefix.'
author_final = next((A / n for n in ['FINAL_FREEZE.json', 'FINAL_ARTIFACT_FREEZE.json']
                     if (A / n).is_file()), None)
assert author_final is not None, 'Wait for immutable author final handoff.'
assert (A / 'HANDOFF.md').is_file() and (A / 'REPORT.md').is_file()
author_v = read(A / 'evidence/verification.json')
assert 'PASS' in author_v['status']
initial = read(W / 'INITIAL_SOURCE_FREEZE.json')
assert sha(A / 'SOURCE_FREEZE.json') == initial['author_source_freeze']['sha256']
assert read(A / 'SOURCE_FREEZE.json')['files'] == initial['files']
for p, digest in initial['files'].items():
    assert sha(p) == digest, ('Immutable target body drift', p)

controls = {Path(__file__), W / 'INITIAL_SOURCE_FREEZE.json',
            ROOT / 'coord/LOCAL_ENVIRONMENT.json', author_final}
frozen = {}


def lock_manifest(path):
    controls.add(path)
    entries = read(path)['files']
    entries = entries.items() if isinstance(entries, dict) else (
        (row['path'], row['sha256']) for row in entries)
    count = 0
    for raw, value in entries:
        p = Path(raw) if Path(raw).is_absolute() else path.parent / raw
        digest = value['sha256'] if isinstance(value, dict) else value
        assert sha(p) == digest, ('Frozen artifact drift', p)
        key = str(p.resolve())
        assert key not in frozen or frozen[key] == digest
        frozen[key] = digest
        controls.add(p)
        count += 1
    return count


author_frozen_count = lock_manifest(author_final)
peer_dirs = ['fixed_chart_incoming_extension_peer', 'finite_fixed_factorization_cover_peer',
             'subordinate_cubical_grid_peer', 'cubical_grid_incoming_peer',
             'cubical_incoming_faces_peer', 'model_window_self_compression_peer',
             'finite_parameter_family_pasting_peer']
peer_freeze_counts = {}
for name in peer_dirs:
    peer_freeze_counts[name] = lock_manifest(BASE / name / 'FINAL_REVIEW_FREEZE.json')
# These author manifests bind the old-object ledger and deterministic fresh bytes
# used by two peers whose small final manifests do not include their object file.
for name, filename in [('fixed_chart_incoming_extension', 'FINAL_ARTIFACT_FREEZE.json'),
                       ('finite_parameter_family_pasting', 'FINAL_FREEZE.json')]:
    peer_freeze_counts[name + '_inherited_author_manifest'] = lock_manifest(BASE / name / filename)

cfg = read(A / 'environment.json')
tool = Path(cfg['tool']).resolve()
paths = list(dict.fromkeys(map(Path, cfg['LEAN_PATH'].split(os.pathsep))))
assert all(p.is_dir() for p in paths)
assert all(not (p / (m + '.olean')).exists() for p in paths for m in MODS)
expected = {
    'FixedChartIncomingExtension': BASE / 'fixed_chart_incoming_extension_peer/attempt2/objects/FixedChartIncomingExtension.olean',
    'FiniteFixedFactorizationCover': BASE / 'finite_fixed_factorization_cover_peer/evidence/objects/FiniteFixedFactorizationCover.olean',
    'SubordinateCubicalGrid': BASE / 'subordinate_cubical_grid_peer/evidence/objects/SubordinateCubicalGrid.olean',
    'CubicalGridIncoming': BASE / 'cubical_grid_incoming_peer/evidence/objects/CubicalGridIncoming.olean',
    'GridCellParameterization': BASE / 'cubical_grid_incoming_peer/evidence/objects/GridCellParameterization.olean',
    'SquareIncomingFaces': BASE / 'cubical_incoming_faces_peer/evidence/objects/SquareIncomingFaces.olean',
    'CubicalIncomingFaces': BASE / 'cubical_incoming_faces_peer/evidence/objects/CubicalIncomingFaces.olean',
    'ModelWindowSelfCompression': BASE / 'model_window_self_compression_peer/evidence/objects/ModelWindowSelfCompression.olean',
    'FixedFactorizationChartExtension': BASE / 'model_window_self_compression_peer/evidence/objects/FixedFactorizationChartExtension.olean',
    'FiniteParameterFamilyPasting': BASE / 'finite_parameter_family_pasting_peer/objects/FiniteParameterFamilyPasting.olean'}

# Exact prior ledger of inherited main caches; updated targets are deliberately
# selected from the precise new nonauthor prefixes, not from an author prefix.
old_ledger_path = BASE / 'fixed_chart_incoming_extension/evidence/old-main-object-lock.json'
old_ledger = read(old_ledger_path)
controls.add(old_ledger_path)
cover_ledger_path = BASE / 'finite_fixed_factorization_cover_peer/evidence/prerequisite-pairs.json'
cover_ledger = read(cover_ledger_path)
controls.add(cover_ledger_path)
# The local-factorization branch has four actual modules not imported by the
# old sample branch. Their exact independent cover-peer ledger supplies them.
for module, row in cover_ledger.items():
    if module not in old_ledger:
        old_ledger[module] = {'selected_object': row['selected_path'],
                              'physical_object': row['physical_object'],
                              'sha256': row['sha256']}
direct_fresh_hashes = {}
for module, obj in expected.items():
    physical = str(obj.resolve())
    if physical in frozen:
        direct_fresh_hashes[module] = frozen[physical]
    elif module == 'FixedChartIncomingExtension':
        original = BASE / 'fixed_chart_incoming_extension/evidence/objects/FixedChartIncomingExtension.olean'
        direct_fresh_hashes[module] = frozen[str(original.resolve())]
    elif module == 'FiniteParameterFamilyPasting':
        original = BASE / 'finite_parameter_family_pasting/evidence/objects/FiniteParameterFamilyPasting.olean'
        direct_fresh_hashes[module] = frozen[str(original.resolve())]
    else:
        raise AssertionError(('Unbound direct peer object', module, obj))
    assert sha(obj) == direct_fresh_hashes[module], ('Peer fresh object drift', module)

header_path = A / 'evidence/real-headers.json'
recorded_headers = read(header_path)
headers = {m: Path(d['source']) for m, d in recorded_headers.items()}
recorded_pairs = read(A / 'evidence/prerequisite-pairs.json')
controls.update([header_path, A / 'evidence/prerequisite-pairs.json',
                 A / 'environment.json', A / 'SOURCE_FREEZE.json', tool])


def clean(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
            out.append('\n')
        else:
            out.append(text[i])
            i += 1
    # Only the initial import prefix is consumed below. Delimiter text in legal
    # native body string literals must not reject its already parsed header.
    return ''.join(out)


def imports(path):
    result, prelude = [], False
    for line in clean(path.read_text()).splitlines():
        line = line.strip()
        if not line or line == 'module':
            continue
        if line == 'prelude':
            prelude = True
            continue
        match = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not match:
            break
        result.extend(match[1].split())
    if not prelude and 'Init' not in result:
        result.insert(0, 'Init')
    return result


resolved, edges = {}, {}


def visit(module):
    if module in resolved:
        return
    p = headers[module]
    assert p.is_file()
    resolved[module], edges[module] = p, imports(p)
    assert edges[module] == recorded_headers[module]['imports'], ('Changed header', module)
    for dependency in edges[module]:
        visit(dependency)


for module in MODS:
    assert headers[module] == A / (module + '.lean')
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',
                         clean(headers[module].read_text()))
    visit(module)
assert set(resolved) == set(recorded_headers)
assert set(recorded_pairs) == set(resolved) - set(MODS)
assert 'LashofHandleContract' in resolved
assert 'Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.LashofHandleContract' not in resolved
assert 'UniformParameterTimeFactorization' not in resolved

# Compare source bytes against independent source/hash banks wherever previously
# bound. Any remainder is explicitly reported as an inherited author source
# snapshot, not relabelled independent/root acceptance of the old closure.
source_bank = {}
for bank_path in [BASE / 'finite_fixed_factorization_cover_peer/evidence/hashes-after.json',
                  BASE / 'subordinate_cubical_grid_peer/evidence/hashes-after.json',
                  BASE / 'cubical_grid_incoming_peer/evidence/hashes-after.json',
                  BASE / 'cubical_incoming_faces_peer/evidence/hashes-after.json',
                  BASE / 'finite_parameter_family_pasting_peer/hashes-after.json']:
    controls.add(bank_path)
    for raw, digest in read(bank_path).items():
        if str(raw).endswith('.lean'):
            key = str(Path(raw).resolve())
            assert key not in source_bank or source_bank[key] == digest, ('Prior source-bank disagreement', key)
            source_bank[key] = digest
additional_source_bank_paths = [
    BASE / 'time_pasting_prerequisite_review/evidence/hashes-after.json',
    OLD / 'research/parallel_codex/lashof_initial_collar_extension/independent-review/evidence/hashes-after.json',
    OLD / 'research/parallel_codex/lashof_vertical_coordinates/independent-review/evidence/hashes-after.json',
    OLD / 'research/parallel_codex/lashof_path_cube_adapter_review/evidence/hashes-after.json']
for bank_path in additional_source_bank_paths:
    if not bank_path.is_file():
        continue
    controls.add(bank_path)
    for raw, digest in read(bank_path).items():
        p = Path(raw) if Path(raw).is_absolute() else OLD / raw
        if str(p).endswith('.lean'):
            key = str(p.resolve())
            assert key not in source_bank or source_bank[key] == digest, ('Prior source-bank disagreement', key)
            source_bank[key] = digest
for raw, digest in frozen.items():
    if raw.endswith('.lean'):
        assert raw not in source_bank or source_bank[raw] == digest
        source_bank[raw] = digest
for row in read(BASE / 'model_window_self_compression_peer/evidence/direct-dependencies.json').values():
    key = str(Path(row['source']).resolve())
    assert key not in source_bank or source_bank[key] == row['source_sha256']
    source_bank[key] = row['source_sha256']

tracked = set(resolved.values()) | controls
matched, source_reconfirmation = {}, {}
for module, path in resolved.items():
    if module in MODS:
        continue
    rec = recorded_pairs[module]
    assert path == Path(rec['source']) and sha(path) == rec['source_sha256'], module
    fragment = Path(*module.split('.')).with_suffix('.olean')
    selected = next((p / fragment for p in paths if (p / fragment).is_file()), None)
    assert selected is not None and str(selected) == rec['selected_object'], module
    assert str(selected.resolve()) == rec['physical_object']
    assert sha(selected) == rec['sha256'], ('Author snapshot/cache mismatch', module)
    if module in expected:
        assert selected == expected[module] and sha(selected) == direct_fresh_hashes[module]
        object_role = 'EXACT_NEW_INTERNAL_NONAUTHOR_PEER_FRESH_OBJECT'
    else:
        prior = old_ledger[module]
        assert sha(selected) == prior['sha256'], ('Prior peer closure object mismatch', module)
        assert selected == Path(prior['selected_object']), ('Prior peer closure path mismatch', module)
        object_role = 'EXACT_INHERITED_PEER_CLOSURE_MAIN_OBJECT; OLD_ACCEPTANCE_SCOPE_RETAINED'
    physical_source = str(path.resolve())
    if physical_source in source_bank:
        assert sha(path) == source_bank[physical_source], ('Prior bound source drift', module)
        source_role = 'MATCHES_PRIOR_SOURCE_HASH_BANK'
    else:
        source_role = 'MATCHES_FROZEN_AUTHOR_FRESH3_SOURCE_SNAPSHOT_ONLY; NO_NEW_OLD_CLOSURE_ACCEPTANCE'
    source_reconfirmation[module] = source_role
    family = []
    for member in [selected, selected.with_suffix('.olean.private'),
                   selected.with_suffix('.olean.server'), selected.with_suffix('.ir')]:
        if member.is_file():
            tracked.add(member.resolve())
            family.append({'selected': str(member), 'physical': str(member.resolve()), 'sha256': sha(member)})
    assert family == rec['family'], ('Inherited native family mismatch', module)
    matched[module] = dict(rec, object_role=object_role, source_role=source_role)

EV.mkdir()
OBJ.mkdir()
assert not list(OBJ.iterdir())
save = lambda name, data: (EV / name).write_text(json.dumps(data, indent=2, ensure_ascii=False) + '\n')
config = {'tool': str(tool), 'cwd': str(A),
          'LEAN_PATH': os.pathsep.join(map(str, [OBJ, *paths])),
          'scope': 'NONAUTHOR independent immutable fresh3/all-owned; pending inherited sample chain retained',
          'reviewer_authored_targets': False, 'author_target_fallback': False,
          'formal_prerequisites_all_accepted': False}
save('environment.json', config)
save('frozen-input-checks.json', frozen)
save('peer-freeze-check-counts.json', peer_freeze_counts)
save('prerequisite-pairs.json', matched)
save('real-headers.json', {m: {'source': str(p), 'imports': edges[m]} for m, p in resolved.items()})
save('source-reconfirmation.json', source_reconfirmation)
reader = EV / 'AllOwned.lean'
reader.write_text('import FiniteGridHandleAssembly\n' + r'''open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 let targets : Array Name := #[`GridProcessing,`GridStage,`FiniteGridHandleAssembly]
 let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
''')
signature = EV / 'Signatures.lean'
signature.write_text('''import FiniteGridHandleAssembly
#check @LashofFiniteGridAssembly.exists_initial_stage
#check @LashofFiniteGridAssembly.exists_insert_stage
#check @LashofFiniteGridAssembly.exists_model_family_extension
#print axioms LashofFiniteGridAssembly.exists_model_family_extension
''')
tracked.update([reader, signature, EV / 'environment.json'])
env = {k: v for k, v in os.environ.items() if k in {
    'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
env['LEAN_PATH'] = config['LEAN_PATH']
version = subprocess.check_output([str(tool), '--version'], env=env, text=True, timeout=30).strip()
assert version == 'Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
(EV / 'compiler-version.log').write_text(version + '\n')
tracked.add(EV / 'compiler-version.log')
snapshot = lambda: {str(p.resolve()): sha(p) for p in sorted(tracked)}
before = snapshot()
save('hashes-before.json', before)
runs = []
deadline = time.monotonic() + 900


def run(stage, arguments, text=None):
    remaining = deadline - time.monotonic()
    assert remaining > 0, 'Whole independent compiler gate deadline exhausted.'
    command = [str(tool), '-DautoImplicit=false', '-DmaxHeartbeats=8000000', *arguments]
    started = time.monotonic()
    result = subprocess.run(command, cwd=A, env=env, input=text, capture_output=True,
                            text=True, timeout=remaining)
    log = result.stdout + result.stderr
    (EV / (stage + '.log')).write_text(log)
    runs.append({'stage': stage, 'argv': command, 'exit_code': result.returncode,
                 'seconds': time.monotonic() - started, 'output_bytes': len(log.encode())})
    save('runs.json', runs)
    print(stage, result.returncode, len(log.encode()), flush=True)
    assert result.returncode == 0 and not re.search(r'warning:|error:|sorryAx', log), log[-7000:]
    return log


for module in MODS:
    assert not run('fresh-' + module, ['--root=' + str(A), str(headers[module]),
                                      '-o', str(OBJ / (module + '.olean'))])
fresh = {str(p): sha(p) for p in OBJ.rglob('*') if p.is_file() and not p.is_symlink()}
save('fresh-artifacts.json', fresh)
log = run('all-owned', ['--stdin'], reader.read_text())
actual, rows = {}, []
for line in log.splitlines():
    if line.startswith('LOAD\t'):
        _, module, selected = line.split('\t')
        assert module not in actual
        actual[module] = {'selected_path': selected, 'physical_object': str(Path(selected).resolve()),
                          'sha256': sha(selected)}
    elif line.startswith('DECL\t'):
        row = line.split('\t')[1:]
        assert row[0] in MODS
        rows.append(row)
assert set(actual) == set(resolved), ('Actual loader/header mismatch', set(actual) ^ set(resolved))
for module, rec in matched.items():
    assert actual[module]['selected_path'] == rec['selected_object'], module
    assert actual[module]['physical_object'] == rec['physical_object'], module
    assert actual[module]['sha256'] == rec['sha256'], module
for module in MODS:
    assert actual[module]['selected_path'] == str(OBJ / (module + '.olean'))
assert len({row[1] for row in rows}) == len(rows)
assert sorted(rows) == sorted(read(A / 'evidence/all-owned.json'))
assert len(rows) == author_v['all_owned_count']
save('actual-loader.json', actual)
save('all-owned.json', rows)
run('signatures', ['--stdin'], signature.read_text())
after = snapshot()
save('hashes-after.json', after)
assert before == after, 'Tracked source/cache/input drift during independent gate.'
assert all(sha(p) == digest for p, digest in fresh.items())
for p, digest in initial['files'].items():
    assert sha(p) == digest
counts = {m: sum(r[0] == m for r in rows) for m in MODS}
source_roles = {role: sum(v == role for v in source_reconfirmation.values())
                for role in set(source_reconfirmation.values())}
verification = {
    'status': 'CODEX_INTERNAL_NONAUTHOR_FRESH3_SEMANTIC_KERNEL_PASS_WITH_PROVISIONAL_DEPENDENCIES',
    'recorded_utc': datetime.now(timezone.utc).isoformat(),
    'sources': initial['files'], 'source_order': MODS, 'source_lines': 367,
    'reviewer_authored_targets': False,
    'reviewer_authored_prior_prerequisites': ['FiniteFixedFactorizationCover', 'FiniteParameterFamilyPasting'],
    'fresh_whole_sources': 3, 'whole_source_zero_diagnostics': True,
    'compiler_version': version, 'all_owned': len(rows), 'per_module_owned': counts,
    'public': sum(r[2] == 'false' and r[3] == 'false' for r in rows),
    'internal': sum(r[2] == 'true' for r in rows), 'private': sum(r[3] == 'true' for r in rows),
    'all_private_generated_checked': True, 'std3': True, 'strict_native_safety': True,
    'all_owned_census_matches_author': True, 'actual_loader_count': len(actual),
    'source_headers_equal_actual_loader': True, 'exact_inherited_pairs': len(matched),
    'all_inherited_main_objects_match_prior_peer_closure_or_direct_fresh_peer': True,
    'source_reconfirmation_counts': source_roles,
    'source_main_present_native_family_hashes_unchanged': True, 'tracked_hash_count': len(before),
    'hashes_unchanged': True, 'author_frozen_artifacts_checked': author_frozen_count,
    'prior_peer_freezes_checked': peer_freeze_counts, 'own_prefix_initially_empty': True,
    'target_author_development_fallback': False, 'single_flat_contract_identity': True,
    'new_dependency_objects': {m: str(p) for m, p in expected.items()},
    'old_proofs_rebuilt': False, 'old_declarations_recensused': False,
    'dependency_closure_newly_accepted': False, 'inherited_sample_chain_all_accepted': False,
    'claude_reciprocal_review': False, 'root_acceptance_claimed': False,
    'full_CX101_proved': False, 'original_U_restoration_done_here': False,
    'git_operations': False, 'model_calls': False, 'runs': runs}
save('verification.json', verification)
(W / 'verification.json').write_text(json.dumps(verification, indent=2) + '\n')
print(json.dumps({k: verification[k] for k in ['status', 'all_owned', 'per_module_owned',
      'public', 'internal', 'private', 'actual_loader_count', 'tracked_hash_count',
      'source_reconfirmation_counts']}, indent=2), flush=True)
