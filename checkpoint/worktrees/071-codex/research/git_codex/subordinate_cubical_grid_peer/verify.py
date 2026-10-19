"""Nonauthor fresh1 review; exact frozen Grid2 PEER objects, no author fallback.

Native source-header authority is read from an existing accepted peer manifest;
its extra research modules are NOT imported. Only new review files are written.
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
ROOT = W.parents[2]
LOCAL = json.loads((ROOT / 'coord/LOCAL_ENVIRONMENT.json').read_text())
LEGACY = Path(LOCAL['legacy_root'])
A = W.parent / 'subordinate_cubical_grid'
G = W.parent / 'cubical_grid_incoming'
GP = W.parent / 'cubical_grid_incoming_peer'
MAP = LEGACY / 'research/parallel_codex/local_regular_ambient_factorization_review'
TARGET = 'SubordinateCubicalGrid'
SOURCE = A / (TARGET + '.lean')
EV, OBJ = W / 'evidence', W / 'evidence/objects'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
assert not EV.exists(), 'Preserve prior attempts; fresh prefix must be absent.'
controls = {Path(__file__), W / 'INITIAL_INPUT_FREEZE.json', ROOT / 'coord/LOCAL_ENVIRONMENT.json'}
frozen = {}
for base, filename in [(A, 'FINAL_ARTIFACT_FREEZE.json'), (GP, 'FINAL_REVIEW_FREEZE.json')]:
    data = read(base / filename)
    for raw, value in data['files'].items():
        p = Path(raw) if Path(raw).is_absolute() else base / raw
        expected = value['sha256'] if isinstance(value, dict) else value
        assert sha(p) == expected, ('Frozen input drift', p)
        frozen[str(p.resolve())] = expected
        controls.add(p)
    controls.add(base / filename)
for raw, expected in read(GP / 'evidence/author-input-locks.json').items():
    p = Path(raw)
    assert sha(p) == expected, ('Inherited Grid2 author-input drift', p)
    frozen[str(p.resolve())] = expected
    controls.add(p)
for raw, expected in read(GP / 'evidence/verification.json')['sources'].items():
    p = Path(raw)
    assert sha(p) == expected, ('Inherited Grid2 peer source drift', p)
    frozen[str(p.resolve())] = expected
    controls.add(p)
for raw, expected in read(W / 'INITIAL_INPUT_FREEZE.json').items():
    assert sha(raw) == expected
    controls.add(Path(raw))
assert sha(SOURCE) == '905159d75d0f3d248232b42e6662743062eb36d57598be7e691ce9929832e45e'
assert len(SOURCE.read_text().splitlines()) == 84
peer_status = 'CODEX_INTERNAL_NONAUTHOR_GRID2_PASS_PENDING_ROOT'
if (GP / 'root-acceptance.json').exists():
    receipt = read(GP / 'root-acceptance.json')
    assert receipt['status'] == 'ROOT_ACCEPTED'
    assert sha(GP / 'evidence/verification.json') == receipt['verification_sha256']
    assert sha(GP / 'FINAL_REVIEW_FREEZE.json') == receipt['final_freeze_sha256']
    controls.add(GP / 'root-acceptance.json')
    peer_status = 'ROOT_ACCEPTED_GRID2_EXACT_PEER'
peer_bank = {str(Path(p).resolve()): digest for p, digest in read(GP / 'evidence/hashes-after.json').items()}
assert read(GP / 'evidence/hashes-before.json') == read(GP / 'evidence/hashes-after.json')
peer_bank.update(frozen)
peer_loader = dict(read(GP / 'evidence/actual-loader.json'))
source_bank = {(LEGACY / p).resolve() if not Path(p).is_absolute() else Path(p).resolve(): digest
               for p, digest in read(MAP / 'evidence/hashes-after.json').items()}
headers = {m: (LEGACY / d['source'] if not Path(d['source']).is_absolute() else Path(d['source']))
           for m, d in read(MAP / 'evidence/real-headers.json').items()}
headers.update({m: G / (m + '.lean') for m in ('CubicalGridIncoming', 'GridCellParameterization')})
headers[TARGET] = SOURCE
map_receipt = read(MAP / 'root-acceptance.json')
for key, name in [('verification_sha256', 'verification.json'), ('report_sha256', 'REPORT.md'),
                  ('final_freeze_sha256', 'FINAL_REVIEW_FREEZE.json')]:
    assert sha(MAP / name) == map_receipt[key], ('Source-map receipt drift', name)
    controls.add(MAP / name)
controls.update([MAP / 'root-acceptance.json', MAP / 'evidence/real-headers.json',
                 MAP / 'evidence/hashes-after.json', GP / 'evidence/actual-loader.json',
                 GP / 'evidence/environment.json', GP / 'evidence/hashes-after.json'])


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
    return ''.join(out)


def imports(p):
    result, prelude = [], False
    for line in clean(p.read_text()).splitlines():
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


assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', clean(SOURCE.read_text()))
resolved, edges = {}, {}


def visit(m):
    if m in resolved:
        return
    p = headers[m]
    resolved[m], edges[m] = p, imports(p)
    for dependency in edges[m]:
        visit(dependency)


visit(TARGET)
assert 'LashofHandleContract' in resolved
assert not any(m in resolved for m in ['Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.LashofHandleContract',
    'NormalizedHandleExtension', 'SampleCollarRegions', 'ParameterLocalGermExtension',
    'UniformParameterTimeFactorization', 'LocalRegularAmbientFactorization'])
paths = list(dict.fromkeys(map(Path, read(GP / 'evidence/environment.json')['LEAN_PATH'].split(os.pathsep))))
assert paths[0] == GP / 'evidence/objects'
assert all(p.is_dir() and not (p / (TARGET + '.olean')).exists() for p in paths)
matched, tracked = {}, set(resolved.values()) | controls
for m, source in resolved.items():
    if m == TARGET:
        continue
    expected_source = frozen[str(source.resolve())] if m in {'CubicalGridIncoming', 'GridCellParameterization'} else source_bank[source.resolve()]
    assert sha(source) == expected_source, ('Inherited source mismatch', m)
    fragment = Path(*m.split('.')).with_suffix('.olean')
    selected = next((p / fragment for p in paths if (p / fragment).is_file()), None)
    assert selected is not None and str(selected) == peer_loader[m], ('Changed peer selection', m)
    expected_object = peer_bank[str(Path(peer_loader[m]).resolve())]
    assert sha(selected) == expected_object
    family = []
    for p in [selected, selected.with_suffix('.olean.private'), selected.with_suffix('.olean.server'), selected.with_suffix('.ir')]:
        if p.is_file():
            digest = sha(p)
            assert digest == peer_bank[str(p.resolve())], ('Inherited compiler family drift', m, p)
            tracked.add(p.resolve())
            family.append({'path': str(p), 'physical_path': str(p.resolve()), 'sha256': digest})
    matched[m] = {'source': str(source), 'source_sha256': expected_source, 'selected_path': str(selected),
                  'physical_object': str(selected.resolve()), 'sha256': expected_object, 'family': family,
                  'status': peer_status if m in {'CubicalGridIncoming', 'GridCellParameterization'} else 'INHERITED_NATIVE_OR_ACCEPTED_FLAT_CONTRACT'}
tool = Path(LOCAL['lean']).resolve()
tracked.add(tool)
EV.mkdir()
OBJ.mkdir()
assert not list(OBJ.iterdir())
save = lambda name, data: (EV / name).write_text(json.dumps(data, indent=2, ensure_ascii=False) + '\n')
config = {'tool': str(tool), 'cwd': str(A), 'LEAN_PATH': os.pathsep.join(map(str, [OBJ, *paths])),
          'scope': 'NONAUTHOR independent subordinate-grid fresh1/all-owned; Grid2 peer objects read-only',
          'target_fallback': False, 'grid_peer_status': peer_status, 'native_audit_only_import_Lean': False}
save('environment.json', config)
save('prerequisite-pairs.json', matched)
save('real-headers.json', {m: {'source': str(p), 'imports': edges[m]} for m, p in resolved.items()})
save('input-freeze-checks.json', frozen)
reader = EV / 'AllOwned.lean'
reader.write_text('import SubordinateCubicalGrid\n' + r'''open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if owner == `SubordinateCubicalGrid then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
''')
signature = EV / 'Signatures.lean'
signature.write_text('''import SubordinateCubicalGrid
open Set Metric LashofHandleContract LashofCubicalGrid LashofSubordinateCubicalGrid
#check @coordinate_dist_le_of_mem_cell
#check @dist_le_of_mem_parameterCell
#check @exists_subordinate_grid
#check @exists_subordinate_cell_maps
example {N : ℕ} (hN : 0 < N) (a : GridIndex 0 N) {x y : Cube 0 × unitInterval}
    (hx : x ∈ parameterCell a) (hy : y ∈ parameterCell a) :
    dist x y ≤ 1/(N : ℝ) := dist_le_of_mem_parameterCell hN a hx hy
example {k : ℕ} (a : GridIndex k 1) {x y : Cube k × unitInterval}
    (hx : x ∈ parameterCell a) (hy : y ∈ parameterCell a) : dist x y ≤ 1 := by
  simpa using dist_le_of_mem_parameterCell (by decide : 0 < 1) a hx hy
#print axioms exists_subordinate_cell_maps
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


def run(stage, path, output=None):
    command = [str(tool), '-DautoImplicit=false', '-DmaxHeartbeats=8000000']
    command += ['--root=' + str(A), str(path), '-o', str(output)] if output else ['--stdin']
    started = time.monotonic()
    result = subprocess.run(command, cwd=A, env=env, input=None if output else path.read_text(),
                            capture_output=True, text=True, timeout=600)
    log = result.stdout + result.stderr
    (EV / (stage + '.log')).write_text(log)
    runs.append({'stage': stage, 'command': command, 'exit_code': result.returncode,
                 'seconds': time.monotonic() - started, 'output_bytes': len(log.encode()),
                 'source_sha256': sha(path), 'warning_count': log.count('warning:')})
    save('runs.json', runs)
    print(stage, result.returncode, len(log.encode()), flush=True)
    assert result.returncode == 0 and not re.search(r'warning:|error:|sorryAx', log), log[-7000:]
    if output:
        assert not log
    return log


run('fresh-target', SOURCE, OBJ / (TARGET + '.olean'))
fresh = {str(p): sha(p) for p in OBJ.rglob('*') if p.is_file() and not p.is_symlink()}
save('fresh-artifacts.json', fresh)
log = run('all-owned', reader)
actual, rows = {}, []
for line in log.splitlines():
    if line.startswith('LOAD\t'):
        _, module, selected = line.split('\t')
        assert module not in actual
        actual[module] = {'selected_path': selected, 'physical_object': str(Path(selected).resolve()), 'sha256': sha(selected)}
    elif line.startswith('DECL\t'):
        row = line.split('\t')[1:]
        assert row[0] == TARGET
        rows.append(row)
assert set(actual) == set(resolved), (set(actual) - set(resolved), set(resolved) - set(actual))
for module, pair in matched.items():
    assert all(actual[module][key] == pair[key] for key in actual[module]), ('Actual loader mismatch', module)
assert actual[TARGET]['physical_object'] == str(OBJ / (TARGET + '.olean'))
assert sorted(rows) == sorted(read(A / 'evidence/all-owned.json'))
assert len(rows) == 5 and len({r[1] for r in rows}) == 5
save('actual-loader.json', actual)
save('all-owned.json', rows)
run('signatures-and-boundary-specializations', signature)
after = snapshot()
save('hashes-after.json', after)
assert before == after
assert all(sha(p) == digest for p, digest in fresh.items())
verification = {'status': 'NONAUTHOR_INDEPENDENT_FRESH1_SEMANTIC_KERNEL_PASS',
    'recorded_utc': datetime.now(timezone.utc).isoformat(), 'source': str(SOURCE), 'source_sha256': sha(SOURCE),
    'source_lines': 84, 'reviewer_authored_target': False, 'fresh_whole_sources': 1,
    'toolchain': version, 'whole_source_zero_diagnostics': True, 'all_owned': len(rows),
    'public': sum(r[2] == 'false' and r[3] == 'false' for r in rows),
    'private': sum(r[3] == 'true' for r in rows), 'internal': sum(r[2] == 'true' for r in rows),
    'all_private_generated_checked': True, 'std3': True, 'strict_native_safety': True,
    'actual_loader_count': len(actual), 'exact_inherited_pairs': len(matched),
    'mathematical_headers_equal_actual_loader': True, 'explicit_audit_Lean_import': False,
    'author_loader_count_including_Lean_audit_import': 5900,
    'tracked_hash_count': len(before), 'hashes_unchanged': True,
    'selected_source_main_and_present_native_families_rehashed': True,
    'empty_fresh_prefix': True, 'author_development_target_fallback': False,
    'grid2_peer_objects_used': str(GP / 'evidence/objects'), 'grid2_peer_status': peer_status,
    'author_target_status_in_frozen_handoff': 'AUTHOR_VERIFIED_PENDING_PEER',
    'author_freeze_artifacts_checked': len(read(A / 'FINAL_ARTIFACT_FREEZE.json')['files']),
    'grid_peer_freeze_artifacts_checked': len(read(GP / 'FINAL_REVIEW_FREEZE.json')['files']),
    'author_all_owned_census_exact_match': True, 'flat_contract_only': True,
    'old_proofs_rebuilt_or_recensused': False, 'source_map_research_modules_imported': False,
    'claude_reciprocal_review': False, 'root_acceptance_claimed': False,
    'whole_closed_cells_subordinate': True, 'literal_b_parameter_values': True,
    'k0_and_N1_native_specializations_checked': True, 'full_CX101_proved': False,
    'LashofB_proved': False, 'original_poincare_complete': False, 'runs': runs}
save('verification.json', verification)
print('INDEPENDENT PASS', len(rows), len(actual), len(before), peer_status, flush=True)
