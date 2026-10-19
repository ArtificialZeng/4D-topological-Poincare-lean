"""Codex internal nonauthor fresh1/all-owned review of the frozen cover producer.

Only this new directory is writable. No Git, previous proof rebuild, source
identity substitution, or target development-object fallback is permitted.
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
AUTHOR = W.parent / 'finite_fixed_factorization_cover'
ROOT = W.parents[2]
LOCAL = json.loads((ROOT / 'coord/LOCAL_ENVIRONMENT.json').read_text())
LEGACY = Path(LOCAL['legacy_root'])
PRIOR = LEGACY / 'research/parallel_codex/local_regular_ambient_factorization_review'
OLD_PEER = PRIOR
TARGET = 'FiniteFixedFactorizationCover'
SOURCE = AUTHOR / (TARGET + '.lean')
EV, OBJ = W / 'evidence', W / 'evidence/objects'


def read(p):
    return json.loads(Path(p).read_text())


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def clean(s):
    result, pos, depth = [], 0, 0
    while pos < len(s):
        if s.startswith('/-', pos):
            depth += 1
            pos += 2
        elif depth and s.startswith('-/', pos):
            depth -= 1
            pos += 2
        elif depth:
            pos += 1
        elif s.startswith('--', pos):
            end = s.find('\n', pos)
            pos = len(s) if end == -1 else end
            result.append('\n')
        else:
            result.append(s[pos])
            pos += 1
    return ''.join(result)


def imports(p):
    result, prelude = [], False
    for line in clean(Path(p).read_text()).splitlines():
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


assert not EV.exists(), 'Fresh evidence must start absent; preserve prior attempts.'
author_final = read(AUTHOR / 'FINAL_FREEZE.json')
author_locks = {}
for name, entry in author_final['files'].items():
    path = AUTHOR / name
    expected = entry['sha256'] if isinstance(entry, dict) else entry
    assert sha(path) == expected, path
    author_locks[path] = expected
assert sha(SOURCE) == '99219bf34b71d4cdd18f591dee0b453c4592d2855873be94dcebacc7fd1a8c59'

assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', clean(SOURCE.read_text()))
controls = set(author_locks) | {AUTHOR / 'FINAL_FREEZE.json',Path(__file__), AUTHOR / 'TARGET.md', ROOT / 'coord/LOCAL_ENVIRONMENT.json',
            ROOT / 'coord/tasks/CX-001.md', ROOT / 'research/git_codex/cx101_global_assembly_design/REPORT.md'}
def full(path):
    p = Path(path)
    return p if p.is_absolute() else LEGACY / p


freeze = read(PRIOR / 'FINAL_REVIEW_FREEZE.json')
freeze_matches = {}
for name, entry in freeze['files'].items():
    p = Path(name)
    path = full(name) if p.is_absolute() or str(p).startswith(('research/', 'stable435/', 'toolchains/')) else PRIOR / p
    expected = entry['sha256'] if isinstance(entry, dict) else entry
    assert sha(path) == expected, ('Direct prerequisite frozen artifact drift', path)
    freeze_matches[str(path)] = expected
    controls.add(path)
controls.add(PRIOR / 'FINAL_REVIEW_FREEZE.json')
receipt = read(OLD_PEER / 'root-acceptance.json')
assert receipt['status'] == 'ROOT_ACCEPTED'
old_receipt_checks = {}
for key, name in [('verification_sha256', 'verification.json'), ('report_sha256', 'REPORT.md'),
                  ('final_freeze_sha256', 'FINAL_REVIEW_FREEZE.json')]:
    path = OLD_PEER / name
    actual = sha(path)
    old_receipt_checks[name] = {'expected': receipt[key], 'actual': actual, 'match': actual == receipt[key]}
    controls.add(path)
controls.add(OLD_PEER / 'root-acceptance.json')
old_receipt_reconfirmed = all(x['match'] for x in old_receipt_checks.values())
previous_before = read(PRIOR / 'evidence/hashes-before.json')
raw_bank = read(PRIOR / 'evidence/hashes-after.json')
assert previous_before == raw_bank
bank = {str(full(p).resolve()): digest for p, digest in raw_bank.items()}
previous_loader = read(PRIOR / 'evidence/actual-loader.json')
headers = {m: full(v['source']) for m, v in read(PRIOR / 'evidence/real-headers.json').items()}
headers[TARGET] = SOURCE
base_config = read(PRIOR / 'evidence/environment.json')
base_paths = list(dict.fromkeys(map(Path, base_config['LEAN_PATH'].split(os.pathsep))))
assert all(p.is_dir() for p in base_paths)
assert all(not (p / (TARGET + '.olean')).exists() for p in base_paths)
resolved, edges = {}, {}


def visit(m):
    if m in resolved:
        return
    path = headers[m]
    resolved[m], edges[m] = path, imports(path)
    for dependency in edges[m]:
        visit(dependency)


visit(TARGET)
assert 'LashofHandleContract' in resolved
assert 'Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.LashofHandleContract' not in resolved
assert 'UniformParameterTimeFactorization' not in resolved
matched, tracked = {}, set(resolved.values()) | controls
for module, source in resolved.items():
    if module == TARGET:
        continue
    expected_source = bank[str(source.resolve())]
    assert sha(source) == expected_source, ('Prerequisite source drift', module, source)
    fragment = Path(*module.split('.')).with_suffix('.olean')
    selected = next((p / fragment for p in base_paths if (p / fragment).is_file()), None)
    assert selected is not None, ('Missing prerequisite object', module)
    physical = selected.resolve()
    previous = previous_loader[module]
    assert sha(physical) == previous['sha256'], ('Prerequisite object drift', module, physical)
    assert str(physical) == previous['resolved_path'], ('Prerequisite realpath drift', module)
    matched[module] = {'source': str(source), 'source_sha256': expected_source,
                       'selected_path': str(selected), 'physical_object': str(physical),
                       'sha256': sha(physical),
                       'status': 'DIRECT_ROOT_ACCEPTED_SOURCE_OBJECT' if module in {
                           'RegularFamilyFibers', 'LocalRegularAmbientFactorization'} else
                       'INHERITED_RECORDED_PREREQUISITE'}
    tracked.add(physical)
tool = Path(LOCAL['lean']).resolve()
tracked.add(tool)
EV.mkdir()
OBJ.mkdir()
assert not list(OBJ.iterdir())


def save(name, data):
    (EV / name).write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n')


environment = {'tool': str(tool), 'cwd': str(W),
               'LEAN_PATH': os.pathsep.join(map(str, [OBJ, *base_paths])),
               'scope': 'CODEX_INTERNAL_NONAUTHOR_FRESH1; frozen source, own empty objects, exact accepted old pairs; not Claude review',
               'own_prefix_initially_empty': True, 'target_fallback': False,
               'pending_prerequisites': [],
               'old_proofs_rebuilt': False, 'old_declarations_recensused': False,
               'dependency_provenance': 'DIRECT_ROOT_RECEIPT_RECONFIRMED_EXACT_PAIRS' if old_receipt_reconfirmed
               else 'NOT_RECONFIRMED'}
save('environment.json', environment)
save('prerequisite-pairs.json', matched)
save('provenance-checks.json', {'local_factorization_peer_freeze': freeze_matches,
                              'old_root_receipt': old_receipt_checks,
                              'old_root_receipt_reconfirmed': old_receipt_reconfirmed,
                              'local_factorization_has_root_acceptance': True,
                              'claude_reciprocal_review_performed': False})
save('real-headers.json', {m: {'source': str(p), 'imports': edges[m]} for m, p in resolved.items()})
reader = EV / 'AllOwned.lean'
reader.write_text('import ' + TARGET + '\n' + r'''open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if owner == `FiniteFixedFactorizationCover then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
''')
signature = EV / 'Signatures.lean'
signature.write_text('import ' + TARGET + '\n' + ''.join('#check @LashofFiniteFixedFactorization.' + n + '\n'
    for n in ['FixedChart', 'FixedChart.tau', 'FixedChart.tau_isLocalHomeomorph',
              'FixedChart.tau_factorization', 'exists_centered_chart',
              'exists_finite_fixed_factorization_cover', 'attachingWindow', 'isCompact_attachingWindow',
              'attaching_subset_window', 'attachingWindow_subset_collar',
              'exists_finite_attaching_factorization_cover']) +
    '#print axioms LashofFiniteFixedFactorization.exists_finite_attaching_factorization_cover\n')
tracked.update([reader, signature, EV / 'environment.json'])
env = {k: v for k, v in os.environ.items() if k in {
    'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
env['LEAN_PATH'] = environment['LEAN_PATH']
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
    command += ['--root=' + str(AUTHOR), str(path), '-o', str(output)] if output else ['--stdin']
    started = time.monotonic()
    result = subprocess.run(command, cwd=W, env=env, input=None if output else path.read_text(),
                            capture_output=True, text=True, timeout=600)
    log = result.stdout + result.stderr
    (EV / (stage + '.log')).write_text(log)
    runs.append({'stage': stage, 'command': command, 'exit_code': result.returncode,
                 'seconds': time.monotonic() - started, 'output_bytes': len(log.encode()),
                 'warning_count': log.count('warning:'), 'source_sha256': sha(path),
                 'output_sha256': sha(output) if output and output.exists() else None})
    save('runs.json', runs)
    print(stage, result.returncode, len(log.encode()), flush=True)
    assert result.returncode == 0 and not re.search(r'warning:|error:|sorryAx', log), log[-10000:]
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
        physical = Path(selected).resolve()
        actual[module] = {'selected_path': selected, 'physical_object': str(physical), 'sha256': sha(physical)}
    elif line.startswith('DECL\t'):
        _, module, name, internal, private, raw = line.split('\t')
        axioms = [x.strip() for x in raw.strip('[]').split(',') if x.strip()]
        assert module == TARGET and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
        rows.append({'module': module, 'name': name, 'internal': internal == 'true',
                     'private': private == 'true', 'axioms': axioms, 'own_axiom': False,
                     'unsafe': False, 'partial': False, 'implemented_by': False})
assert set(actual) == set(resolved), (set(actual) - set(resolved), set(resolved) - set(actual))
for module, record in matched.items():
    assert all(actual[module][k] == record[k] for k in actual[module]), ('Actual loader mismatch', module)
assert actual[TARGET]['physical_object'] == str(OBJ / (TARGET + '.olean'))
assert rows and len(rows) == len({r['name'] for r in rows})
save('actual-loader.json', actual)
save('all-owned-declarations.json', rows)
run('signatures', signature)
after = snapshot()
save('hashes-after.json', after)
assert before == after
assert all(sha(p) == digest for p, digest in fresh.items())
verification = {
    'status': 'CODEX_INTERNAL_NONAUTHOR_FRESH1_SEMANTIC_PASS_NOT_CLAUDE_REVIEW', 'recorded_utc': datetime.now(timezone.utc).isoformat(),
    'source': str(SOURCE), 'source_sha256': sha(SOURCE), 'source_lines': len(SOURCE.read_text().splitlines()),
    'mathematical_author': 'Codex proper_joint_review', 'independent_review': True,
    'claude_reciprocal_review_performed': False, 'root_acceptance_claimed': False,
    'toolchain': version, 'fresh_whole_sources': 1, 'zero_diagnostics': True,
    'all_owned': len(rows), 'public': sum(not r['internal'] and not r['private'] for r in rows),
    'internal': sum(r['internal'] for r in rows), 'private': sum(r['private'] for r in rows),
    'all_private_generated_checked': True, 'std3': True, 'strict_native_safety': True,
    'actual_loader_count': len(actual), 'exact_inherited_pairs': len(matched),
    'tracked_hash_count': len(before), 'hashes_unchanged': True,
    'empty_fresh_prefix': True, 'author_development_target_fallback': False,
    'flat_contract_only': True, 'uniform_time_imported': False,
    'old_sources_rebuilt': False, 'old_declarations_recensused': False,
    'selected_source_main_object_pairs_rehashed': True, 'old_native_companions_rehashed': False,
    'dependency_provenance': environment['dependency_provenance'],
    'direct_prerequisite_root_receipt_reconfirmed': old_receipt_reconfirmed, 'pending_prerequisites': environment['pending_prerequisites'],
    'finite_fixed_factorization_cover_produced': True, 'whole_collar_source_homeomorphisms': True,
    'joint_forward_inverse': True, 'fixed_actual_compact_window': True,
    'choices_independent_of_future_front_or_germ': True, 'actual_grid_geometry_proved': False,
    'CubicalIndexOneHandleInput_proved': False, 'LashofB_proved': False, 'S2_proved': False,
    'original_poincare_complete': False, 'runs': runs}
for path, digest in author_locks.items(): assert sha(path) == digest, path
oldrows = read(AUTHOR / 'evidence/all-owned-declarations.json')
assert sorted(rows,key=lambda r:r['name']) == sorted(oldrows,key=lambda r:r['name'])
assert not any(m in actual for m in ['SampleCollarRegions','NormalizedHandleExtension','ParameterLocalGermExtension','UniformParameterTimeFactorization','ModelWindowSelfCompression'])
assert not actual[TARGET]['physical_object'].startswith(str(AUTHOR.resolve()) + '/')
verification.update(author_final_freeze_sha256=sha(AUTHOR / 'FINAL_FREEZE.json'),author_artifact_locks_rechecked=len(author_locks),all_owned_census_matches_author=True,reviewer='Codex internal nonauthor proof-body review; not Claude reciprocal acceptance',peer_objects=str(OBJ))
save('verification.json', verification)
print('CODEX INTERNAL NONAUTHOR PASS', len(rows), len(actual), len(before), environment['dependency_provenance'], flush=True)
