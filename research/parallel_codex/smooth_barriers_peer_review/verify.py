"""Independent complete-source check of the two actual capped smooth-barrier modules."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess, sys, time
sys.dont_write_bytecode = True
peer = Path(__file__).resolve().parent
root = peer.parents[2]
work = peer.with_name('proper_recognition') / 'round6'
project = root / 'stable435/formal'
reference = root / 'stable435/differential-geometry'
tool = root / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
ev = peer / 'evidence'; obj = ev / 'objects'
ev.mkdir(exist_ok=True); obj.mkdir(exist_ok=True)
assert not list(obj.iterdir()), 'Preserve finished independent objects.'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
expected = {
    'CappedSmoothBarriers.lean': '05d9455aa184102a930b9c5f988622877459a231fc0d2ba10b4aca1297eb7d40',
    'ControlledSmoothBarriers.lean': 'daaf3334676579a118dcaf5ceaaa286a7926db0a6d790a8c2a946a505b3c14f1'
}
sources = [work / n for n in expected]
assert all(sha(work / n) == h for n, h in expected.items())
author = json.loads((work / 'evidence/verification.json').read_text())
assert author['status'] == 'PASS' and author['source_freeze'] == expected
conf = json.loads((work / 'evidence/environment.json').read_text())
base = [p for p in conf['LEAN_PATH'].split(os.pathsep) if Path(p).resolve() != (work / 'objects').resolve()]
names = {p.stem for p in sources}
assert not [(d, n) for d in base for n in names if (Path(d) / (n + '.olean')).exists()]
search = [Path(p) for p in conf['source_search_paths']]
spec = importlib.util.spec_from_file_location('frozen_canonical_parser', root / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec); spec.loader.exec_module(parser)
clean = parser.without_comments
def imports(p):
    out = []
    for line in clean(p.read_text()).splitlines():
        line = line.strip()
        if not line or line in ('module', 'prelude'): continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not m: break
        out.extend(m[1].split())
    return out
seen = set(); resolved = {}; unresolved = set()
def visit(p):
    p = p.resolve()
    if p in seen: return
    seen.add(p)
    for name in imports(p):
        rel = Path(*name.split('.')).with_suffix('.lean')
        found = next((d / rel for d in search if (d / rel).is_file()), None)
        if found is None: unresolved.add(name)
        else: resolved[name] = found.resolve(); visit(found)
init = tool.parent.parent / 'src/lean/Init.lean'
resolved['Init'] = init.resolve(); visit(init)
for p in sources: visit(p)
headers = len(seen)
assert not unresolved, sorted(unresolved)
author_cache = json.loads((work / 'evidence/old-cache-reuse.json').read_text())
cache = {}; missing = []
for name, source in sorted(resolved.items()):
    if name in names: continue
    rel = Path(*name.split('.')).with_suffix('.olean')
    selected = next((Path(d) / rel for d in base if (Path(d) / rel).is_file()), None)
    if selected is None: missing.append(name); continue
    entry = dict(path=str(selected.relative_to(root)), source=str(source.relative_to(root)),
                 sha256=sha(selected), source_sha256=sha(source))
    if name in author_cache:
        for key in entry: assert entry[key] == author_cache[name][key], (name, key)
    if entry['path'].startswith('research/'):
        assert '_peer_review/evidence/objects/' in entry['path']
        assert author_cache[name]['source_matches_independent_freeze']
    cache[name] = entry; seen.add(selected.resolve())
assert not missing, missing
packages = [p for p in (project / '.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]
for d in [project, reference] + packages:
    for name in ['lakefile.toml', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain']:
        if (d / name).is_file(): seen.add((d / name).resolve())
pattern = re.compile(r'^(?:@\[[^\n]*?\]\s*)*(?P<private>private\s+)?(?:(?:noncomputable|public|protected)\s+)*(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)', re.M)
public = []; private = []; inventory = []; forbidden = []
for p in sources:
    body = clean(p.read_text())
    ns = re.findall(r'^namespace\s+(\S+)', body, re.M)
    assert ns == ['Poincare4D.RegularProperEnds']
    entries = []
    for m in pattern.finditer(body):
        d = dict(name=ns[0] + '.' + m['name'], kind=m['kind'], private=bool(m['private']), source=str(p.relative_to(root)), line=body.count('\n', 0, m.start()) + 1)
        entries.append(d); (private if m['private'] else public).append(d)
    inventory.append(dict(source=str(p.relative_to(root)), declarations=entries))
    forbidden += re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', body)
queries = [d['name'] for d in public]
assert len(queries) == len(set(queries)) == 6 and len(private) == 4 and not forbidden
assert queries == sum(json.loads((work / 'evidence/declarations.json').read_text()).values(), [])
audit = ev / 'AxiomAudit.lean'
audit.write_text('import ControlledSmoothBarriers\n' + ''.join('#print axioms ' + n + '\n' for n in queries))
config = ev / 'environment.json'
config.write_text(json.dumps(dict(LEAN_PATH=os.pathsep.join([str(obj)] + base), source_search_paths=list(map(str, search)), author_new_objects_removed=True), indent=2) + '\n')
(ev / 'old-cache-reuse.json').write_text(json.dumps(cache, indent=2) + '\n')
(ev / 'inventory.json').write_text(json.dumps(inventory, indent=2) + '\n')
for p in [Path(__file__).resolve(), tool, root / 'research/build435stable/verify-current.py', audit, config, ev / 'old-cache-reuse.json', ev / 'inventory.json', work / 'source-freeze.json', work / 'HANDOFF.md', work / 'PROGRESS.json', work / 'evidence/verification.json', work / 'evidence/environment.json', work / 'evidence/old-cache-reuse.json', work / 'evidence/reviewed-prerequisite-provenance.json']:
    seen.add(p.resolve())
hashes = lambda: {str(p.relative_to(root)): sha(p) for p in sorted(seen)}
before = hashes(); (ev / 'hashes-before.json').write_text(json.dumps(before, indent=2) + '\n')
print('preflight', headers, 'headers', len(cache), 'old objects', len(before), 'hashes', flush=True)
env = os.environ.copy(); env['LEAN_PATH'] = json.loads(config.read_text())['LEAN_PATH']
runs = []
for p in sources + [audit]:
    cmd = [str(tool), '--root=' + str(p.parent), str(p)]
    if p in sources: cmd += ['-o', str(obj / (p.stem + '.olean'))]
    t = time.monotonic(); r = subprocess.run(cmd, cwd=project, env=env, capture_output=True, text=True)
    log = r.stdout + r.stderr; (ev / (p.stem + '.log')).write_text(log)
    runs.append(dict(stage=p.stem, command=cmd, exit_code=r.returncode, diagnostic_bytes=len(log.encode()), warnings=log.count('warning:'), seconds=round(time.monotonic() - t, 3)))
    print(p.stem, r.returncode, len(log.encode()), flush=True)
    if r.returncode: print(log, flush=True); break
log = (ev / 'AxiomAudit.log').read_text() if len(runs) == 3 else ''
blocks = re.findall(r"^'([^']+)' (depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)", log, re.M)
by_name = {n: sorted(a.strip() for a in re.search(r'\[([^\]]*)\]', s)[1].split(',') if a.strip()) if '[' in s else [] for n, s in blocks}
after = hashes(); (ev / 'hashes-after.json').write_text(json.dumps(after, indent=2) + '\n')
(ev / 'axioms-by-declaration.json').write_text(json.dumps(by_name, indent=2) + '\n')
passed = len(runs) == 3 and all(r['exit_code'] == 0 and not r['warnings'] for r in runs) and all(not r['diagnostic_bytes'] for r in runs[:2]) and list(by_name) == queries and all(set(v) <= {'propext', 'Classical.choice', 'Quot.sound'} for v in by_name.values()) and before == after
result = dict(sources={str(p.relative_to(root)): sha(p) for p in sources}, source_count=2, public_count=6, private_helper_count=4, all_public_queries=queries, runs=runs, actual_import_header_source_count=headers, implicit_Init_closure_included=True, reused_old_object_count=len(cache), reused_independent_research_objects=sum(d['path'].startswith('research/') for d in cache.values()), tracked_hash_count=len(before), hashes_unchanged=before == after, forbidden_tokens=forbidden, unresolved_imports=sorted(unresolved), missing_old_objects=missing, author_new_objects_removed=True, scope='Independent fresh two complete sources and all six declarations; four private definitions/proofs read. Actual ambient smooth compact superlevels and all five end controls only; no common regular value, regular frontier atlas, smoothing existence, proper product or original theorem.', recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(), toolchain=subprocess.check_output([str(tool), '--version'], text=True).strip())
result['pass'] = passed
(ev / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
print('FINAL', passed, flush=True)
raise SystemExit(0 if passed else 1)
