"""Independent frozen-source fresh3/all5 review; only reviewed predecessor objects reused."""
from pathlib import Path
import collections, datetime, hashlib, importlib.util, json, os, re, subprocess, sys, time
sys.dont_write_bytecode = True
PEER = Path(__file__).resolve().parent
ROOT = PEER.parents[2]
AUTHOR_DIR = PEER.with_name('core_relative_homotopy')
PREVIOUS = PEER.with_name('proper_recognition_peer_review')
PREVIOUS_OBJECTS = PREVIOUS / 'evidence/objects'
PROJECT = ROOT / 'stable435/formal'
REFERENCE = ROOT / 'stable435/differential-geometry'
TOOL = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
EV = PEER / 'evidence'
OBJ = EV / 'objects'
EV.mkdir(exist_ok=True)
OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()), 'Preserve any completed independent evidence.'
EXPECTED = {
    'research/parallel_codex/core_collar_absorption/CoreCollarAbsorption.lean':
        '4d446f604e46a7a147a6e9461b293f3d12c43448eeacc441e5e0e2a35ee822e6',
    'research/parallel_codex/core_relative_homotopy/MappingCylinderRelative.lean':
        'bd26d0efd906d74cd7f9cd1d67d247b6e3a417e1708dc9cd54b22acf02c62fd5',
    'research/parallel_codex/core_relative_homotopy/ActualCoreRelative.lean':
        '3dc012cc020ee991c62fb2bb5fec790a703276eda7b82234d3d4257d80abd135',
}
PREDECESSORS = {
    'research/parallel_codex/proper_recognition/ProperCoreExtension.lean':
        'f0c913a05408be84ac674c698a8c70d2144e5560f6a4703f86966a47546c32a8',
    'research/parallel_codex/proper_recognition/CoreBoundaryMaps.lean':
        'f435ae09730b1d423c10c781db9e84e3956f30067b7cc6f79121167f115b012f',
}
sources = [ROOT / n for n in EXPECTED]
AUTHOR = AUTHOR_DIR / 'bundle-evidence/verification.json'
CONFIG = AUTHOR_DIR / 'bundle-evidence/environment.json'
FREEZE = AUTHOR_DIR / 'bundle-source-freeze.json'
PREVIOUS_RESULT = PREVIOUS / 'evidence/verification.json'
PREVIOUS_HASHES = PREVIOUS / 'evidence/hashes-after.json'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
author = json.loads(AUTHOR.read_text())
previous = json.loads(PREVIOUS_RESULT.read_text())
old_hashes = json.loads(PREVIOUS_HASHES.read_text())
assert author['status'] == 'PASS' and previous['pass']
assert json.loads(FREEZE.read_text()) == PREDECESSORS | EXPECTED
assert all(sha(ROOT / n) == h for n, h in (PREDECESSORS | EXPECTED).items())
for name in ['ProperCoreExtension', 'CoreBoundaryMaps']:
    p = PREVIOUS_OBJECTS / (name + '.olean')
    # The previous gate hashed its *reused* objects, not its new outputs.
    # Validate output provenance, then hash these selected outputs in this gate.
    run = next(r for r in previous['runs'] if r['stage'] == name)
    assert p.is_file() and run['exit_code'] == 0 and run['command'][-1] == str(p)
spec = importlib.util.spec_from_file_location('core_relative_peer_parser', ROOT / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
clean = parser.without_comments
ordinary_base = [b for b in json.loads(CONFIG.read_text())['LEAN_PATH'].split(os.pathsep)
                 if '/research/' not in b]
assert ordinary_base and all('/research/' not in b for b in ordinary_base)
base = [str(PREVIOUS_OBJECTS)] + ordinary_base
modules = {p.stem: p for p in sources}
fallbacks = [dict(module=n, path=str(Path(b) / (n + '.olean')))
             for b in base for n in modules if (Path(b) / (n + '.olean')).is_file()]
assert not fallbacks
packages = sorted(p for p in (PROJECT / '.lake/packages').iterdir()
                  if p.is_dir() and not p.name.startswith('.'))
search = [ROOT / 'research/parallel_codex/core_collar_absorption', AUTHOR_DIR,
          ROOT / 'research/parallel_codex/proper_recognition', PROJECT, REFERENCE] + packages + [
          TOOL.parent.parent / 'src/lean', TOOL.parent.parent / 'src/lean/lake']

def imports(p):
    out = []
    for line in clean(p.read_text()).splitlines():
        line = line.strip()
        if not line or line in ['module', 'prelude']:
            continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not m:
            break
        out.extend(m[1].split())
    return out

seen, resolved, unresolved = set(), {}, set()
def visit(p):
    p = p.resolve()
    if p in seen:
        return
    seen.add(p)
    for n in imports(p):
        rel = Path(*n.split('.')).with_suffix('.lean')
        found = next((d / rel for d in search if (d / rel).is_file()), None)
        if found is None:
            unresolved.add(n)
        else:
            resolved[n] = found.resolve()
            visit(found)
for p in sources:
    visit(p)
header_count = len(seen)
assert not unresolved, sorted(unresolved)
cache, missing = {}, []
for n, source in sorted(resolved.items()):
    if n in modules:
        continue
    rel = Path(*n.split('.')).with_suffix('.olean')
    obj = next((Path(d) / rel for d in base if (Path(d) / rel).is_file()), None)
    if obj is None:
        missing.append(n)
    else:
        cache[n] = dict(path=str(obj.relative_to(ROOT)), source=str(source.relative_to(ROOT)),
                        already_independently_reviewed_predecessor=n in ['ProperCoreExtension', 'CoreBoundaryMaps'])
        seen.add(obj.resolve())
assert not missing, missing
assert {n for n, d in cache.items() if '/research/' in '/' + d['path']} == {'ProperCoreExtension', 'CoreBoundaryMaps'}
print('closure', header_count, 'headers', len(cache), 'reused objects; exactly two reviewed research prerequisites', flush=True)
for d in [PROJECT, REFERENCE] + packages:
    for n in ['lakefile.toml', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain']:
        if (d / n).is_file():
            seen.add((d / n).resolve())
pattern = re.compile(r'^(?P<private>private\s+)?(?:(?:noncomputable|public|protected)\s+)*(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)', re.M)
public, private, inventory, forbidden = [], [], [], []
counts = {'CoreCollarAbsorption': 1, 'MappingCylinderRelative': 3, 'ActualCoreRelative': 1}
for p in sources:
    body = clean(p.read_text())
    ns = re.findall(r'^namespace\s+(\S+)', body, re.M)
    expected_ns = 'Poincare4D.CoreCollarAbsorption' if p.stem == 'CoreCollarAbsorption' else 'Poincare4D.CoreRelativeHomotopy'
    assert ns == [expected_ns]
    pp, pv = [], []
    for m in pattern.finditer(body):
        declaration = dict(kind=m['kind'], name=ns[0] + '.' + m['name'],
                           line=body.count('\n', 0, m.start()) + 1,
                           source=str(p.relative_to(ROOT)))
        (pv if m['private'] else pp).append(declaration)
    assert len(pp) == counts[p.stem], (p, pp)
    public += pp
    private += pv
    inventory.append(dict(source=str(p.relative_to(ROOT)), sha256=sha(p), imports=imports(p), public=pp, private=pv))
    forbidden += [dict(source=str(p.relative_to(ROOT)), token=m[0])
                  for m in re.finditer(r'\b(?:sorry|admit|axiom|sorryAx|implemented_by|unsafe)\b', body)]
queries = [d['name'] for d in public]
assert len(queries) == len(set(queries)) == 5 and not private and not forbidden
inventory_file = EV / 'inventory.json'
inventory_file.write_text(json.dumps(inventory, indent=2) + '\n')
audit = EV / 'AxiomAudit.lean'
audit.write_text('import ActualCoreRelative\n' + ''.join('#print axioms ' + n + '\n' for n in queries))
conf = EV / 'environment.json'
conf.write_text(json.dumps(dict(LEAN_PATH=os.pathsep.join([str(OBJ)] + base),
    source_search_paths=list(map(str, search)), author_research_paths_removed=True,
    permitted_reviewed_prerequisites=str(PREVIOUS_OBJECTS.relative_to(ROOT)),
    new_source_object_fallbacks=fallbacks, cwd=str(PROJECT)), indent=2) + '\n')
cache_file = EV / 'cache-reuse.json'
cache_file.write_text(json.dumps(cache, indent=2) + '\n')
headers_file = EV / 'resolved-header-sources.json'
headers_file.write_text(json.dumps({n: str(p.relative_to(ROOT)) for n, p in sorted(resolved.items())}, indent=2) + '\n')
freeze_input = EV / 'freeze-input.json'
freeze_input.write_text(json.dumps(dict(new_sources=EXPECTED, reviewed_prerequisite_sources=PREDECESSORS,
    predecessor_evidence=str(PREVIOUS_RESULT.relative_to(ROOT)), author_evidence=str(AUTHOR.relative_to(ROOT))), indent=2) + '\n')
for p in [Path(__file__).resolve(), ROOT / 'research/build435stable/verify-current.py', AUTHOR, CONFIG,
          FREEZE, PREVIOUS_RESULT, PREVIOUS_HASHES, PREVIOUS / 'REPORT.md', TOOL,
          inventory_file, audit, conf, cache_file, headers_file, freeze_input]:
    seen.add(p.resolve())
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in sorted(seen)}
before = hashes()
(EV / 'hashes-before.json').write_text(json.dumps(before, indent=2) + '\n')
print('preflight', len(sources), 'fresh sources', len(queries), 'public', len(before), 'hashes', flush=True)
env = os.environ.copy()
env['LEAN_PATH'] = json.loads(conf.read_text())['LEAN_PATH']
runs = []
for p in sources + [audit]:
    cmd = [str(TOOL), '--root=' + str(p.parent), str(p)]
    if p in sources:
        cmd += ['-o', str(OBJ / (p.stem + '.olean'))]
    started = time.monotonic()
    result = subprocess.run(cmd, cwd=PROJECT, env=env, capture_output=True, text=True)
    log = result.stdout + result.stderr
    (EV / (p.stem + '.log')).write_text(log)
    runs.append(dict(stage=p.stem, exit_code=result.returncode, diagnostic_bytes=len(log.encode()),
                     warnings=log.count('warning:'), command=cmd, seconds=round(time.monotonic() - started, 3)))
    print(p.stem, result.returncode, len(log.encode()), flush=True)
    if result.returncode:
        print(log, flush=True)
        break
log = (EV / 'AxiomAudit.log').read_text() if len(runs) == 4 else ''
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
blocks = re.findall(r"^'([^']+)' (depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)", log, re.M)
by_name = {n: sorted(a.strip() for a in re.search(r'\[([^\]]*)\]', v)[1].split(',') if a.strip())
           if '[' in v else [] for n, v in blocks}
axioms = sorted({a for aa in by_name.values() for a in aa})
(EV / 'axioms-by-declaration.json').write_text(json.dumps(by_name, indent=2) + '\n')
after = hashes()
(EV / 'hashes-after.json').write_text(json.dumps(after, indent=2) + '\n')
standard = ['Classical.choice', 'Quot.sound', 'propext']
passed = (len(runs) == 4 and all(r['exit_code'] == 0 and r['warnings'] == 0 for r in runs)
    and all(r['diagnostic_bytes'] == 0 for r in runs[:3]) and reported == queries
    and all(by_name[n] == standard for n in queries) and before == after
    and all(sha(ROOT / n) == h for n, h in (PREDECESSORS | EXPECTED).items()))
verification = dict(source_count=3, public_count=5, all_public_queries=queries, private_helper_count=len(private),
    axioms=axioms, axiom_set_counts=dict(collections.Counter(', '.join(a) if a else 'none' for a in by_name.values())),
    sources=EXPECTED, reviewed_prerequisite_sources=PREDECESSORS, runs=runs,
    actual_import_header_source_count=header_count, reused_object_count=len(cache),
    already_reviewed_research_prerequisite_object_count=2, tracked_hash_count=len(before),
    hashes_unchanged=before == after, forbidden_tokens=forbidden, unresolved_imports=sorted(unresolved),
    missing_reused_objects=missing, new_source_object_fallbacks=fallbacks,
    scope='Independent full frozen-source semantics plus empty-prefix whole3/all5 official4.35. Exactly two already independently reviewed prerequisite objects reused; all author new-module objects excluded. Actual recursive header, configuration, selected reused-object, toolchain and review-control hashes checked. Reused transitive objects were not rebuilt.',
    recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    toolchain=subprocess.check_output([str(TOOL), '--version'], text=True).strip(),
    both_core_inverse_homotopies_relative=True, full_puncture_proper_homotopy_equivalence_proved=False)
verification['pass'] = passed
(EV / 'verification.json').write_text(json.dumps(verification, indent=2) + '\n')
print('FINAL', passed, header_count, len(cache), len(before), flush=True)
raise SystemExit(0 if passed else 1)
