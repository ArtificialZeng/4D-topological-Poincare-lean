"""Independent fresh4/all19 actual capped-space end equivalences; reviewed14 objects reused."""
from pathlib import Path
import collections, datetime, hashlib, importlib.util, json, os, re, subprocess, sys, time
sys.dont_write_bytecode = True
PEER = Path(__file__).resolve().parent
ROOT = PEER.parents[2]
AUTHOR_DIR = PEER.with_name('proper_recognition')/'round3'
OLD2 = PEER.with_name('proper_recognition_peer_review')
OLD3 = PEER.with_name('core_relative_peer_review')
OLD6 = PEER.with_name('proper_equivalence_peer_review')
OLD_CAP = PEER.with_name('capped_cobordism_boundary_peer_review')
PROJECT = ROOT / 'stable435/formal'
REFERENCE = ROOT / 'stable435/differential-geometry'
TOOL = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
EV = PEER / 'evidence'
OBJ = EV / 'objects'
EV.mkdir(exist_ok=True)
OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()), 'Preserve completed independent evidence.'
EXPECTED = {
 'research/parallel_codex/proper_recognition/round3/ActualCapControl.lean':'4e34cf3cc5965a0d860a730e9354774cfe078cda7bda0046ea74251dd10110d2',
 'research/parallel_codex/proper_recognition/round3/ProperHomotopyControl.lean':'b3f0b81dc9febcb5f6dc9d90bc36f5e2ca23ac92becfba1f27fccdad8f4ddae5',
 'research/parallel_codex/proper_recognition/round3/CappedEndTransfer.lean':'d77691ffe48ab50883bd7103272b13f08a01437236b7d410f926c2128da61a5d',
 'research/parallel_codex/proper_recognition/round3/ActualProperCobordism.lean':'1791a9bf07db12aa73e357f589659f50d955c4c7ae1da6c08ec55300ebc59acd'}
sources = [ROOT / n for n in EXPECTED]
AUTHOR = AUTHOR_DIR / 'evidence/verification.json'
CONFIG = AUTHOR_DIR / 'evidence/environment.json'
FREEZE = AUTHOR_DIR / 'source-freeze.json'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
author = json.loads(AUTHOR.read_text())
assert author['status'] == 'PASS' and author['public_declarations'] == 118
PREVIOUS_RESULTS = [old / 'evidence/verification.json' for old in [OLD2, OLD3, OLD6, OLD_CAP]]
PREREQUISITE_OBJECTS = [old / 'evidence/objects' for old in [OLD_CAP, OLD6, OLD3, OLD2]]
PREDECESSORS = {}
prior_outputs = {}
for old, evidence in zip([OLD2, OLD3, OLD6, OLD_CAP], PREVIOUS_RESULTS):
    result = json.loads(evidence.read_text())
    assert result['pass']
    selected={n:h for n,h in result['sources'].items() if old!=OLD_CAP or Path(n).stem in {'StandardCappedCylinder','StandardCapEnds','CappedMaps'}}
    PREDECESSORS.update(selected)
    for source in selected:
        name = Path(source).stem
        obj = old / 'evidence/objects' / (name + '.olean')
        run = next(r for r in result['runs'] if r['stage'] == name)
        assert obj.is_file() and run['exit_code'] == 0 and run['command'][-1] == str(obj)
        prior_outputs[name] = dict(path=str(obj.relative_to(ROOT)), sha256=sha(obj), evidence=str(evidence.relative_to(ROOT)))
assert len(PREDECESSORS) == 14
assert json.loads(FREEZE.read_text()) == PREDECESSORS | EXPECTED
assert all(sha(ROOT / n) == h for n, h in (PREDECESSORS | EXPECTED).items())
spec = importlib.util.spec_from_file_location('actual_proper_cobordism_peer_parser', ROOT / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
clean = parser.without_comments
ordinary_base = [b for b in json.loads(CONFIG.read_text())['LEAN_PATH'].split(os.pathsep)
                 if '/research/' not in b]
assert ordinary_base and all('/research/' not in b for b in ordinary_base)
base = list(map(str, PREREQUISITE_OBJECTS)) + ordinary_base
modules = {p.stem: p for p in sources}
fallbacks = [dict(module=n, path=str(Path(b) / (n + '.olean')))
             for b in base for n in modules if (Path(b) / (n + '.olean')).is_file()]
assert not fallbacks
packages = sorted(p for p in (PROJECT / '.lake/packages').iterdir()
                  if p.is_dir() and not p.name.startswith('.'))
search = [AUTHOR_DIR, PEER.with_name('proper_recognition')/'round2', ROOT / 'research/parallel_codex/core_collar_absorption',
          ROOT / 'research/parallel_codex/core_relative_homotopy',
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
                        already_independently_reviewed_predecessor=n in prior_outputs)
        seen.add(obj.resolve())
assert not missing, missing
assert {n for n, d in cache.items() if '/research/' in '/' + d['path']} == set(prior_outputs)
print('closure', header_count, 'headers', len(cache), 'reused objects; exactly fourteen reviewed research prerequisites', flush=True)
for d in [PROJECT, REFERENCE] + packages:
    for n in ['lakefile.toml', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain']:
        if (d / n).is_file():
            seen.add((d / n).resolve())
pattern = re.compile(r'^(?:@\[[^\n]*?\]\s*)*(?P<private>private\s+)?(?:(?:noncomputable|public|protected)\s+)*(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)', re.M)
public, private, inventory, forbidden = [], [], [], []
counts = {'ActualCapControl':10,'ProperHomotopyControl':4,'CappedEndTransfer':3,'ActualProperCobordism':2}
for p in sources:
    body = clean(p.read_text())
    ns = re.findall(r'^namespace\s+(\S+)', body, re.M)
    expected_ns = 'Poincare4D.ProperCobordism'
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
assert len(queries) == len(set(queries)) == 19 and not private and not forbidden
inventory_file = EV / 'inventory.json'
inventory_file.write_text(json.dumps(inventory, indent=2) + '\n')
audit = EV / 'AxiomAudit.lean'
audit.write_text('import ActualProperCobordism\n' + ''.join('#print axioms ' + n + '\n' for n in queries))
conf = EV / 'environment.json'
conf.write_text(json.dumps(dict(LEAN_PATH=os.pathsep.join([str(OBJ)] + base),
    source_search_paths=list(map(str, search)), author_research_paths_removed=True,
    permitted_reviewed_prerequisites=[str(p.relative_to(ROOT)) for p in PREREQUISITE_OBJECTS],
    new_source_object_fallbacks=fallbacks, cwd=str(PROJECT)), indent=2) + '\n')
cache_file = EV / 'cache-reuse.json'
cache_file.write_text(json.dumps(cache, indent=2) + '\n')
headers_file = EV / 'resolved-header-sources.json'
headers_file.write_text(json.dumps({n: str(p.relative_to(ROOT)) for n, p in sorted(resolved.items())}, indent=2) + '\n')
freeze_input = EV / 'freeze-input.json'
freeze_input.write_text(json.dumps(dict(new_sources=EXPECTED, reviewed_prerequisite_sources=PREDECESSORS,
    predecessor_evidence=[str(p.relative_to(ROOT)) for p in PREVIOUS_RESULTS], reviewed_prerequisite_objects=prior_outputs, author_evidence=str(AUTHOR.relative_to(ROOT))), indent=2) + '\n')
for p in [Path(__file__).resolve(), ROOT / 'research/build435stable/verify-current.py', AUTHOR, CONFIG,
          FREEZE, *PREVIOUS_RESULTS, OLD2 / 'REPORT.md', OLD3 / 'REPORT.md', OLD6 / 'REPORT.md', OLD_CAP / 'REPORT.md',
          OLD2 / 'evidence/hashes-after.json', OLD3 / 'evidence/hashes-after.json', OLD6 / 'evidence/hashes-after.json', OLD_CAP / 'evidence/hashes-after.json',
          AUTHOR_DIR / 'HANDOFF.md', AUTHOR_DIR / 'PROGRESS.json', TOOL,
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
log = (EV / 'AxiomAudit.log').read_text() if len(runs) == 5 else ''
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
blocks = re.findall(r"^'([^']+)' (depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)", log, re.M)
by_name = {n: sorted(a.strip() for a in re.search(r'\[([^\]]*)\]', v)[1].split(',') if a.strip())
           if '[' in v else [] for n, v in blocks}
axioms = sorted({a for aa in by_name.values() for a in aa})
(EV / 'axioms-by-declaration.json').write_text(json.dumps(by_name, indent=2) + '\n')
after = hashes()
(EV / 'hashes-after.json').write_text(json.dumps(after, indent=2) + '\n')
standard = ['Classical.choice', 'Quot.sound', 'propext']
passed = (len(runs) == 5 and all(r['exit_code'] == 0 and r['warnings'] == 0 for r in runs)
    and all(r['diagnostic_bytes'] == 0 for r in runs[:4]) and reported == queries
    and all(by_name[n] == standard for n in queries) and before == after
    and all(sha(ROOT / n) == h for n, h in (PREDECESSORS | EXPECTED).items()))
verification = dict(source_count=4, public_count=19, all_public_queries=queries, private_helper_count=len(private),
    axioms=axioms, axiom_set_counts=dict(collections.Counter(', '.join(a) if a else 'none' for a in by_name.values())),
    sources=EXPECTED, reviewed_prerequisite_sources=PREDECESSORS, runs=runs,
    actual_import_header_source_count=header_count, reused_object_count=len(cache),
    already_reviewed_research_prerequisite_object_count=14, tracked_hash_count=len(before),
    hashes_unchanged=before == after, forbidden_tokens=forbidden, unresolved_imports=sorted(unresolved),
    missing_reused_objects=missing, new_source_object_fallbacks=fallbacks,
    scope='Independent complete actual-end consumer semantics plus empty-prefix whole4/all19 official4.35. Exactly fourteen independently reviewed predecessor objects reused; all author round3 objects excluded. Actual recursive header, configuration, selected reused-object, toolchain and review-control hashes checked. Reused transitive objects were not rebuilt.',
    recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    toolchain=subprocess.check_output([str(TOOL), '--version'], text=True).strip(),
    original_h_and_p_only_geometric_inputs=True,actual_cap_open_nonempty_closed_disk_interior=True,
    both_actual_end_inclusions_have_proper_inverses=True,all_four_inverse_homotopies_full_cylinder_proper=True,
    smoothing_or_product_or_unconditional_original_endpoint_proved=False)
verification['pass'] = passed
(EV / 'verification.json').write_text(json.dumps(verification, indent=2) + '\n')
print('FINAL', passed, header_count, len(cache), len(before), flush=True)
raise SystemExit(0 if passed else 1)
