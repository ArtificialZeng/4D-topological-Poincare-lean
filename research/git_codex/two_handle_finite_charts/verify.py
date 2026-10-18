"""Actual fresh1 author gate, exact inherited pairs and complete native census.

Only this directory is writable. No Git commands or old proof rebuilds occur.
The generic prerequisite remains an author-only submission pending peer review.
"""
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import time

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
GEN = Path('/Users/zeng/Lean4D-worktrees/auto-codex-3')
A = GEN / 'research/git_codex/generic_regular_factorization'
P = ROOT / 'research/git_codex/two_handle_geometry_peer'
GEO = ROOT / 'research/git_codex/two_handle_geometry/TwoHandleGeometry.lean'
TARGET = 'TwoHandleFiniteCharts'
SOURCE = W / (TARGET + '.lean')
EV, OBJ = W / 'evidence', W / 'evidence/objects'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
assert not EV.exists(), 'Retain previous attempts rather than overwrite evidence'
frozen_source = read(W / 'SOURCE_FREEZE.json')['sources']
assert frozen_source == {str(SOURCE): sha(SOURCE)}
controls = {}


def pin(path, expected=None):
    path = Path(path).resolve(strict=True)
    actual = sha(path)
    assert expected is None or actual == expected, ('Frozen prerequisite drift', str(path), actual, expected)
    if str(path) in controls:
        assert controls[str(path)] == actual
    controls[str(path)] = actual


freeze_path = GEN / 'coord/milestones/CX102-TARGET-FACTORIZATION/FROZEN_RECEIPT.json'
pin(freeze_path, 'db3100691eb8bed21b215488a75bc7391e1ed2d18f534bd64f559984fd66a1b5')
frozen = read(freeze_path)
for name, expected in frozen['files'].items():
    pin(GEN / name, expected)
submission_path = GEN / 'coord/handoffs/CX102-TARGET-FACTORIZATION/submission.json'
pin(submission_path)
submission = read(submission_path)
assert submission['candidate_sha'] == '33825281c0a1451c7cc07a3e5f12e0c7bc0feda3'
assert submission['validation']['freeze_sha256'] == sha(freeze_path)
for entry in submission['sources']:
    path = GEN / entry['path']
    pin(path, entry['sha256'])
    raw = path.read_bytes()
    blob = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
    assert blob == entry['git_blob'], ('Recorded source blob identity mismatch', str(path))
gate_path = GEN / frozen['final_gate'] / 'verification.json'
gate = read(gate_path)
assert gate['status'] == 'AUTHOR_KERNEL_PASS_PENDING_PEER' and gate['all_owned_count'] == 37
for name, expected in gate['target_object_hashes'].items():
    pin(GEN / name, expected)
archive_path = GEN / 'coord/milestones/CX102-TARGET-FACTORIZATION/archive-index.json'
archive = read(archive_path)
for entry in archive.values():
    pin(GEN / entry['archived_path'], entry['sha256'])
raw_before = read(A / 'evidence/objects/archive/locks-before.json')
raw_after = read(A / 'evidence/objects/archive/locks-after.json')
assert raw_before == raw_after, 'Inherited generic gate before/after lock contents differ'
# Actual old cache/source/control bytes are checked, not their mathematics rebuilt.
for name, expected in raw_before['controls'].items():
    pin(name, expected)
print('Reconfirmed generic author freeze,3 sources/objects and inherited locks', len(controls), flush=True)
geo_freeze_path = P / 'FINAL_FREEZE.json'
pin(geo_freeze_path)
geo_freeze = read(geo_freeze_path)
for name, entry in geo_freeze['files'].items():
    pin(P / name, entry['sha256'])
geo_gate = read(P / 'evidence/verification.json')
assert geo_gate['status'] == 'ROOT_NONAUTHOR_FRESH2_ALL82_PASS'
pin(GEO, geo_gate['sources'][str(GEO)])
pin(P / 'evidence/objects/TwoHandleGeometry.olean', geo_gate['objects']['TwoHandleGeometry'])
base = read(A / 'environment.json')
paths = list(dict.fromkeys([Path(gate['objects']), P / 'evidence/objects',
    *map(Path, base['LEAN_PATH'].split(':'))]))
assert all(p.is_dir() for p in paths)
assert all(not (p / (TARGET + '.olean')).exists() for p in paths)
tool = Path(base['tool']).resolve(strict=True)
for p in [SOURCE, W / 'TARGET.md', W / 'SOURCE_FREEZE.json', Path(__file__),
          ROOT / 'coord/LOCAL_ENVIRONMENT.json', tool]:
    pin(p)
spec = importlib.util.spec_from_file_location('readonly_generic_header_parser', A / 'provenance.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',
    parser.uncomment(SOURCE.read_text()))
sources = {n: Path(p) for n, p in raw_before['sources'].items()}
sources.update({TARGET: SOURCE, 'TwoHandleGeometry': GEO})
headers, resolved, pairs = {}, {}, {}


def visit(module):
    if module in resolved:
        return
    source = sources[module]
    resolved[module] = source
    headers[module] = parser.imports(source)
    if module in raw_before['headers']:
        assert headers[module] == raw_before['headers'][module], ('Import header drift', module)
    pin(source)
    if module != TARGET:
        rel = module.replace('.', '/') + '.olean'
        selected = next((p / rel for p in paths if (p / rel).is_file()), None)
        assert selected is not None, ('Missing actual dependency object', module)
        physical = selected.resolve(strict=True)
        if module == 'TwoHandleGeometry':
            expected_path = (P / 'evidence/objects/TwoHandleGeometry.olean').resolve()
            expected_hash = geo_gate['objects'][module]
            role = 'ROOT_INTERNAL_NONAUTHOR_GEOMETRY82_PENDING_OPPOSITE'
        elif module in {'GenericLocalRegularFactorization', 'GenericFiniteFactorizationCover'}:
            expected_path = Path(gate['objects']) / rel
            expected_hash = gate['target_object_hashes'][str(expected_path.relative_to(GEN))]
            role = 'AUTHOR_GENERIC37_PENDING_OPPOSITE'
        else:
            expected_path = Path(raw_before['objects'][module])
            expected_hash = raw_before['controls'][str(expected_path.resolve())]
            role = raw_before['kinds'][module]
        assert physical == expected_path.resolve(), ('Selected dependency realpath mismatch', module)
        pin(physical, expected_hash)
        family = {selected, *selected.parent.glob(selected.name + '.*'),
            *selected.parent.glob(selected.stem + '.ir*'), *selected.parent.glob(selected.stem + '.ilean')}
        for p in family:
            if p.is_file():
                expected = raw_before['controls'].get(str(p.resolve()))
                pin(p, expected)
        pairs[module] = {'source': str(source), 'source_sha256': sha(source),
            'selected_object': str(selected), 'physical_object': str(physical),
            'object_sha256': expected_hash, 'role': role,
            'family': {str(p.resolve()): sha(p) for p in family if p.is_file()}}
    for dependency in headers[module]:
        visit(dependency)


visit(TARGET)
visit('Lean')
assert 'LashofHandleContract' in resolved
assert 'Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.LashofHandleContract' not in resolved
assert all(n not in resolved for n in ['CX102GenericFactorizationAudit',
    'LocalRegularAmbientFactorization', 'FiniteFixedFactorizationCover', 'UniformParameterTimeFactorization'])
EV.mkdir()
OBJ.mkdir()
assert not list(OBJ.iterdir())
save = lambda name, value: (EV / name).write_text(json.dumps(value, indent=2) + '\n')
config = {'tool': str(tool), 'cwd': str(W), 'LEAN_PATH': ':'.join(map(str, [OBJ, *paths])),
    'scope': 'AUTHOR_FRESH1; actual p2 collar+generic same-g chart specialization',
    'own_prefix_initially_empty': True, 'target_fallback': False,
    'generic_prerequisite': 'AUTHOR37_PENDING_OPPOSITE_REVIEW',
    'p2_geometry_prerequisite': 'ROOT_NONAUTHOR_PEER82_PENDING_OPPOSITE_REVIEW',
    'old_proofs_rebuilt': False, 'old_declarations_recensused': False}
save('environment.json', config)
save('inherited-source-object-pairs.json', pairs)
save('actual-source-headers.json', {n: {'source': str(resolved[n]), 'imports': ds}
    for n, ds in headers.items()})
save('prerequisite-provenance.json', {'generic_submission_sha': submission['candidate_sha'],
    'generic_frozen_receipt_sha256': sha(freeze_path), 'generic_source_blobs_reconfirmed': True,
    'generic_commit_binding_from_frozen_handoff_no_Git_command': True,
    'generic_all37_author_gate': str(gate_path), 'generic_author_freeze_files': len(frozen['files']),
    'generic_old_lock_count': len(raw_before['controls']), 'generic_old_lock_reconfirmed': True,
    'p2_peer_freeze': str(geo_freeze_path), 'p2_peer_frozen_files': len(geo_freeze['files']),
    'p2_source_sha256': sha(GEO), 'p2_peer_object_sha256': geo_gate['objects']['TwoHandleGeometry'],
    'new_result_author_only': True, 'opposite_engineer_acceptance': False})
reader = EV / 'AllOwned.lean'
reader.write_text('import ' + TARGET + '\nimport Lean\n' + r'''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for m in env.header.moduleNames do
    liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n,ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if env.header.moduleNames[i.toNat]! == `TwoHandleFiniteCharts then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Rejected declaration {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
''')
signatures = EV / 'Signatures.lean'
signatures.write_text('import ' + TARGET + '\n' + ''.join('#check @LashofTwoHandleFiniteCharts.' + n + '\n'
    for n in ['attachingWindow', 'isCompact_attachingWindow', 'attaching_subset_window',
        'attachingWindow_subset_collar', 'attachingWindow_nonempty', 'FixedChart',
        'exists_centered_attaching_chart', 'exists_finite_attaching_factorization_cover',
        'inclusion_handle_witness']) +
    '#check @LashofGenericRegularAmbient.FixedChart.tau_isLocalHomeomorph\n' +
    '#print axioms LashofTwoHandleFiniteCharts.exists_finite_attaching_factorization_cover\n')
for p in [reader, signatures, EV / 'environment.json']:
    pin(p)
env = {k: v for k, v in os.environ.items() if k in {
    'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
env['LEAN_PATH'] = config['LEAN_PATH']
env['PYTHONDONTWRITEBYTECODE'] = '1'
version = subprocess.check_output([str(tool), '--version'], env=env, text=True, timeout=30).strip()
assert version == 'Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
save('hashes-before.json', controls)
runs = []


def run(label, path, output=None):
    command = [str(tool), '-DautoImplicit=false', '-DmaxHeartbeats=4000000']
    command += ['--root=' + str(W), str(path), '-o', str(output)] if output else ['--stdin']
    start = time.monotonic()
    proc = subprocess.run(command, cwd=W, env=env, input=None if output else path.read_text(),
        capture_output=True, text=True, timeout=300)
    log = proc.stdout + proc.stderr
    (EV / (label + '.log')).write_text(log)
    runs.append({'label': label, 'command': command, 'exit_code': proc.returncode,
        'seconds': time.monotonic() - start, 'source_sha256': sha(path),
        'log_sha256': sha(EV / (label + '.log')),
        'object_sha256': sha(output) if output and output.exists() else None})
    save('runs.json', runs)
    print(label, proc.returncode, len(log.encode()), flush=True)
    assert proc.returncode == 0 and not re.search(r'warning:|error:|sorryAx', log), log[-10000:]
    if output:
        assert not log, log
    return log


run('fresh-whole-source', SOURCE, OBJ / (TARGET + '.olean'))
audit = run('native-all-owned', reader)
loads, decls = {}, []
for line in audit.splitlines():
    if line.startswith('LOAD\t'):
        _, module, path = line.split('\t')
        assert module not in loads
        loads[module] = path
    elif line.startswith('DECL\t'):
        _, name, internal, private, axioms = line.split('\t')
        decls.append({'name': name, 'internal': internal == 'true', 'private': private == 'true', 'axioms': axioms})
assert set(loads) == set(resolved), ('Actual/header loader closure mismatch', set(loads) ^ set(resolved))
assert Path(loads[TARGET]).resolve() == (OBJ / (TARGET + '.olean')).resolve()
for module, pair in pairs.items():
    assert Path(loads[module]).resolve() == Path(pair['physical_object']), ('Actual object mismatch', module)
assert decls and any(d['name'].endswith('.exists_finite_attaching_factorization_cover') for d in decls)
assert len({d['name'] for d in decls}) == len(decls)
run('signatures', signatures)
after = {path: sha(path) for path in controls}
save('hashes-after.json', after)
assert after == controls, 'Frozen source/prerequisite/cache drift across actual fresh gate'
save('actual-loader.json', loads)
save('all-owned.json', decls)
v = {'status': 'AUTHOR_FRESH1_ALL_OWNED_PASS_PENDING_PEER',
    'recorded_utc': datetime.now(timezone.utc).isoformat(), 'tool_version': version,
    'source': str(SOURCE), 'source_sha256': sha(SOURCE),
    'object': str(OBJ / (TARGET + '.olean')), 'object_sha256': sha(OBJ / (TARGET + '.olean')),
    'all_owned': len(decls), 'private': sum(d['private'] for d in decls),
    'internal_including_private': sum(d['internal'] for d in decls),
    'all_private_generated_included': True, 'std3_safety_pass': True, 'source_diagnostics': 0,
    'actual_loader_count': len(loads), 'inherited_source_object_pairs': len(pairs),
    'actual_loader_equals_source_header_closure': True, 'locked_files': len(controls),
    'all_hashes_fixed': True, 'own_prefix_initially_empty': True, 'target_fallback': False,
    'generic_author37_pending_opposite': True, 'p2_internal_root_peer82_only': True,
    'old_mathematics_rebuilt_or_recensused': False, 'Git_commands': False,
    'peer_or_root_acceptance_claimed': False, 'full_p2_B_S2_or_original_theorem_complete': False,
    'runs': runs}
save('verification.json', v)
(W / 'verification.json').write_text(json.dumps(v, indent=2) + '\n')
print(json.dumps({k: v[k] for k in ['status', 'all_owned', 'private', 'actual_loader_count', 'locked_files']}, indent=2), flush=True)
