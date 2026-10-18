"""Create a compact, source-complete handoff without modifying any proof source."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, shutil, subprocess, zipfile

r = Path(__file__).resolve().parents[2]
out = r / 'exports'
out.mkdir(exist_ok=True)
stamp = datetime.datetime.now().strftime('%Y%m%d-%H%M%S')
w = out / ('poincare4d-handoff-' + stamp)
w.mkdir()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
main = json.loads((r / 'research/build435stable/main-verification.json').read_text())
assert main['verification_passed'] and main['module_count'] == 321
assert all(sha(r / f) == h for f, h in main['sources'].items())
spec = importlib.util.spec_from_file_location('header_parser', r / 'research/build435stable/verify-current.py')
scan = importlib.util.module_from_spec(spec)
spec.loader.exec_module(scan)

extra_names = ['finite_child_trace_homotopy', 'finite_parent_trace_homotopy', 'infinite_branching_tower']
extras = []
for name in extra_names:
    folder = r / 'research' / name
    d = json.loads((folder / 'evidence/verification.json').read_text())
    expected = d['sources']
    assert d['pass'] and d['hashes_unchanged'] and d['freeze_matches']
    assert not d['forbidden_tokens'] and not d['unresolved_imports']
    assert set(d['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}
    assert expected and all(sha(r / f) == h for f, h in expected.items())
    peer_path = Path('research') / (name + '_peer_review') / 'evidence/verification.json'
    peer = None
    if name == 'finite_child_trace_homotopy':
        peer = json.loads((r / peer_path).read_text())
        assert peer['pass'] and peer['sources'] == expected and peer['all_public_queries'] == d['all_public_queries']
        assert peer['hashes_unchanged'] and peer['freeze_matches']
    extras.append({'folder': str(folder.relative_to(r)), 'sources': expected,
                   'public_queries': d['all_public_queries'],
                   'independent_kernel_check': str(peer_path) if peer else None,
                   'scope': 'Author complete-source kernel and axiom checks passed; independent review ' + ('passed' if peer else 'pending') + '; not integrated into canonical 321 baseline.'})
assert sum(len(e['sources']) for e in extras) == 7
assert sum(e['public_queries'] for e in extras) == 111

selected = set()
def choose(f):
    f = f.resolve()
    assert f.is_file() and f.is_relative_to(r)
    selected.add(f)
formal = r / 'stable435/formal'
for d, dirs, names in os.walk(formal):
    dirs[:] = [n for n in dirs if n not in ['.git', '.lake', '__pycache__']]
    for name in names:
        f = Path(d) / name
        if f.suffix == '.lean' or 'third_party' in f.relative_to(formal).parts or name in ['README.md', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain']:
            choose(f)
for name in ['STATUS.md', 'checkpoint.md', 'problem.md', 'source.md']:
    choose(r / name)
for f in main['sources']:
    choose(r / f)
g = r / 'research/build435stable'
for f in g.iterdir():
    if f.is_file() and (f.name in ['main-build.log', 'main-axioms.log', 'main-verification.json',
                                  'AxiomAudit.lean', 'verify-current.py', 'warnings.json',
                                  'ported-reference.patch'] or f.name.endswith('integration.json')):
        choose(f)
for f in (r / 'research').rglob('*'):
    if not f.is_file():
        continue
    rel = f.relative_to(r / 'research')
    if any(part in ['.git', '.lake', 'objects', '__pycache__'] for part in rel.parts):
        continue
    if f.name in ['README.md', 'REPORT.md', 'HANDOFF.md', 'verification.json']:
        choose(f)
for rel in ['research/reference-reuse/current-reuse.json',
            'research/reference-reuse/frenzymath-repo.json',
            'research/high-dimensional-poincare-reuse-audit.md',
            'research/final_recognition_audit/REPORT.md']:
    if (r / rel).is_file():
        choose(r / rel)
for e in extras:
    folder = r / e['folder']
    for f in folder.rglob('*'):
        if f.is_file() and not any(part in ['objects', '__pycache__', '.lake'] for part in f.relative_to(folder).parts) and f.suffix in ['.py', '.md', '.json', '.lean', '.log']:
            choose(f)
    for f in folder.glob('*.lean'):
        choose(f)
    for f in folder.glob('*.py'):
        choose(f)
    for f in folder.glob('*freeze*.json'):
        choose(f)
    for f in (folder / 'evidence').iterdir():
        if f.is_file() and f.suffix in ['.json', '.lean', '.log']:
            choose(f)

for rel in ['analysis/challenge-requirements.md', 'analysis/official-current-problem-state.json']:
    if (r / rel).is_file():
        choose(r / rel)
benchmark = r / 'analysis/official-benchmark-3f3786f'
for f in benchmark.rglob('*'):
    if f.is_file() and f.suffix in ['.lean', '.md', '.toml', '.json'] or f.is_file() and f.name == 'lean-toolchain':
        choose(f)
for name in extra_names:
    peer = r / 'research' / (name + '_peer_review')
    for f in peer.rglob('*'):
        if f.is_file() and 'objects' not in f.relative_to(peer).parts and '__pycache__' not in f.parts and f.suffix in ['.py', '.md', '.json', '.lean', '.log']:
            choose(f)
wip = r / 'research/homotopic_parent_attachment'
for f in wip.rglob('*'):
    if f.is_file() and not any(part in ['objects', '__pycache__', '.lake'] for part in f.relative_to(wip).parts) and f.suffix in ['.py', '.md', '.json', '.lean', '.log']:
        choose(f)
# Preserve recent raw proofs and their reviews as provenance for the integrated baseline.
recent = ['finite_kink_children_kills', 'finite_pinched_nullity',
          'finite_attachment_off_trace', 'finite_kink_attachment_paths',
          'finite_child_collar_absorption', 'finite_kink_attachment_atlas',
          'parent_sdr_attachment', 'finite_branching_plumbing_tower',
          'span_parent_homeomorph', 'homotopic_parent_attachment',
          'finite_parent_replacement', 'finite_branching_stage_atlas']
for name in recent:
    for suffix in ['', '_peer_review']:
        folder = r / 'research' / (name + suffix)
        for f in folder.rglob('*'):
            if f.is_file() and not any(part in ['objects', '__pycache__', '.lake'] for part in f.relative_to(folder).parts) and f.suffix in ['.py', '.md', '.json', '.lean', '.log']:
                choose(f)
for rel in ['research/final_recognition_audit/source-manifest.json', 'research/toolchain435stable/latest-verification.json']:
    if (r / rel).is_file():
        choose(r / rel)
reference = r / 'stable435/differential-geometry'
for name in ['LICENSE', 'NOTICE', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain']:
    if (reference / name).is_file():
        choose(reference / name)
research_dirs = [r / e['folder'] for e in extras]
search = research_dirs + [formal, reference]
seen, external, missing = set(), set(), set()
def visit(f):
    f = f.resolve()
    if f in seen:
        return
    seen.add(f)
    choose(f)
    for line in scan.without_comments(f.read_text()).splitlines():
        line = line.strip()
        if not line or line in ['module', 'prelude']:
            continue
        m = re.fullmatch(r'(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not m:
            break
        for mod in m[1].split():
            rel = Path(*mod.split('.')).with_suffix('.lean')
            dep = next((base / rel for base in search if (base / rel).is_file()), None)
            if dep:
                visit(dep)
            elif mod.startswith(('Poincare4D', 'PoincareLib', 'DifferentialGeometry')):
                missing.add(mod)
            else:
                external.add(mod)
for f in list(selected):
    if f.suffix == '.lean' and (f.is_relative_to(formal) or f.is_relative_to(reference) or any(f.is_relative_to(p) for p in research_dirs)):
        visit(f)
assert not missing, sorted(missing)
before = {str(f.relative_to(r)): sha(f) for f in sorted(selected)}
for f in sorted(selected):
    dest = w / f.relative_to(r)
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(f, dest)
assert all(sha(r / f) == h and sha(w / f) == h for f, h in before.items())
assert all(sha(w / f) == h for f, h in main['sources'].items())
refs = sorted(f for f in selected if f.is_relative_to(reference) and f.suffix == '.lean')
refmods = ['.'.join(f.relative_to(reference).with_suffix('').parts) for f in refs]
# Package-only root: no proof body from the reference library is changed.
(w / 'stable435/differential-geometry/DifferentialGeometry.lean').write_text(
    '/- Generated handoff root importing only the bundled exact dependency subset. -/\n' +
    ''.join('import ' + mod + '\n' for mod in refmods))
(w / 'stable435/differential-geometry/REFERENCE_SCOPE.md').write_text(
    '# Reference subset\n\n' + str(len(refs)) +
    ' exact proof sources from qinz1yang/differential-geometry@fd2f07fba4c6c102ba626c59153ad98da8f0d442,\n'
    'including the isolated Lean 4.35 compatibility ports, are bundled.\n'
    'This is the complete reference-source import closure of the canonical project and the 7 author-checked frozen extra sources.\n'
    'It is not the whole upstream repository and does not certify the whole repository.\n'
    'DifferentialGeometry.lean is a generated package-only import root. All bundled reference proof bodies are byte-identical to the isolated working copy.\n'
    'Mathlib and other external dependencies are pinned in the Lake manifests and fetched separately.\n')
tools = w / 'tools'
tools.mkdir(exist_ok=True)
shutil.copy2(r / 'research/handoff/verify_bundle_321.py', tools / 'verify_bundle.py')
record = {'canonical_local_modules': 321, 'vendored_reference_modules': 41,
          'canonical_axiom_queries': 5613, 'official_lean': '4.35.0',
          'mathlib_commit': main['required_mathlib_commit'], 'bundled_qinz_proof_sources': len(refs),
          'additional_author_checked_modules': 7, 'additional_author_queries': 111,
          'additional_independently_reviewed_modules': 2,
          'work_in_progress': [],
          'additional_batches': extras, 'original_theorem_complete': False,
          'submitted': False, 'missing_local_or_reference_imports': sorted(missing),
          'externally_fetched_module_roots': sorted(external),
          'original_source_hashes_preserved': before}
(w / 'HANDOFF_MANIFEST.json').write_text(json.dumps(record, indent=2, ensure_ascii=False) + '\n')
(w / 'START_HERE_交接说明.md').write_text((r / 'research/handoff/START_HERE_321.md').read_text())

payload = {str(f.relative_to(w)): sha(f) for f in sorted(w.rglob('*')) if f.is_file()}
(w / 'SHA256SUMS.json').write_text(json.dumps(payload, indent=2, ensure_ascii=False) + '\n')
q = subprocess.run(['python3', str(w / 'tools/verify_bundle.py')], capture_output=True, text=True)
assert q.returncode == 0, q.stdout + q.stderr
(out / (w.name + '-integrity.txt')).write_text(q.stdout + q.stderr)
archive = out / (w.name + '.zip')
with zipfile.ZipFile(archive, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
    for f in sorted(w.rglob('*')):
        if f.is_file():
            z.write(f, arcname=str(Path(w.name) / f.relative_to(w)))
with zipfile.ZipFile(archive) as z:
    assert z.testzip() is None
    assert all(not Path(n).is_absolute() and '..' not in Path(n).parts for n in z.namelist())
    assert not any('__pycache__' in n or n.endswith('.pyc') for n in z.namelist())
    assert len(z.namelist()) == len(payload) + 1
    for name, digest in payload.items():
        assert hashlib.sha256(z.read(str(Path(w.name) / name))).hexdigest() == digest
result = {'archive': str(archive), 'size_bytes': archive.stat().st_size, 'sha256': sha(archive),
          'payload_files': len(payload), 'bundled_reference_proof_sources': len(refs),
          'canonical_modules': 321, 'vendor_modules': 41, 'extra_author_checked_modules': 7,
          'extra_independently_reviewed_modules': 2,
          'crc_pass': True, 'file_hash_pass': True, 'full_original_theorem_complete': False, 'canonical_axiom_queries': 5613, 'extra_axiom_queries': 111}
(out / (w.name + '-receipt.json')).write_text(json.dumps(result, indent=2) + '\n')
(out / 'LATEST_HANDOFF.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))
