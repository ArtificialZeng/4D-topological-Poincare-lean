"""Fresh all-source/all-declaration check of the actual two-ended deformation."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess, sys
sys.dont_write_bytecode = True
work = Path(__file__).resolve().parent
root = work.parents[2]
project = root / 'stable435/formal'
tool = root / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
ev = work / 'evidence'
obj = ev / 'fresh-objects'
obj.mkdir(exist_ok=True)
assert not list(obj.iterdir()), 'Keep completed fresh objects intact.'
sources = [work / n for n in ['CollaredCapSlide.lean', 'CappedBottomDeformation.lean', 'ActualBothStrongDeformations.lean']]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
conf = json.loads((work / 'environment.json').read_text())
base = [p for p in conf['LEAN_PATH'].split(os.pathsep) if Path(p).resolve() != (work / 'objects').resolve()]
search = list(map(Path, conf['source_search_paths']))
names = {p.stem for p in sources}
assert not [(d, n) for d in base for n in names if (Path(d) / (n + '.olean')).exists()]
spec = importlib.util.spec_from_file_location('canonical_parser', root / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
clean = parser.without_comments
seen = set(); resolved = {}; unresolved = set()
def visit(p):
    p = p.resolve()
    if p in seen: return
    seen.add(p)
    for line in clean(p.read_text()).splitlines():
        line = line.strip()
        if not line or line in ('module', 'prelude'): continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not m: break
        for name in m[1].split():
            rel = Path(*name.split('.')).with_suffix('.lean')
            found = next((d / rel for d in search if (d / rel).is_file()), None)
            if found is None: unresolved.add(name)
            else: resolved[name] = found.resolve(); visit(found)
init = tool.parent.parent / 'src/lean/Init.lean'
resolved['Init'] = init.resolve(); visit(init)
for p in sources: visit(p)
headers = len(seen)
assert not unresolved, sorted(unresolved)
peer = work.parent / 'proper_top_deformation_peer_review/evidence'
prior = json.loads((peer / 'verification.json').read_text())
assert prior['pass']
freeze = json.loads((peer / 'freeze-input.json').read_text())
expected = dict(freeze['new_sources']); expected.update(freeze['reviewed_prerequisite_sources'])
historical = json.loads((peer / 'hashes-after.json').read_text())
cache = {}; missing = []
for name, source in sorted(resolved.items()):
    if name in names: continue
    rel = Path(*name.split('.')).with_suffix('.olean')
    selected = next((Path(d) / rel for d in base if (Path(d) / rel).is_file()), None)
    if selected is None: missing.append(name); continue
    entry = dict(path=str(selected.relative_to(root)), source=str(source.relative_to(root)),
                 sha256=sha(selected), source_sha256=sha(source))
    if entry['path'].startswith('research/'):
        assert '_peer_review/evidence/objects/' in entry['path']
        assert expected[entry['source']] == entry['source_sha256']
        if entry['path'] in historical: assert historical[entry['path']] == entry['sha256']
        else:
            assert selected.parent == peer / 'objects'
            assert prior['sources'][entry['source']] == entry['source_sha256']
        entry['source_matches_independent_freeze'] = True
    cache[name] = entry; seen.add(selected.resolve())
assert not missing, missing
pattern = re.compile(r'^(?:@\[[^\n]*?\]\s*)*(?P<private>private\s+)?(?:(?:noncomputable|public|protected)\s+)*(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)', re.M)
public = []; private = []; inventory = []; forbidden = []
for p in sources:
    body = clean(p.read_text())
    assert re.findall(r'^namespace\s+(\S+)', body, re.M) == ['Poincare4D.ProperCobordism']
    entries = []
    for m in pattern.finditer(body):
        d = dict(name='Poincare4D.ProperCobordism.' + m['name'], kind=m['kind'], private=bool(m['private']), source=str(p.relative_to(root)), line=body.count('\n', 0, m.start()) + 1)
        entries.append(d); (private if m['private'] else public).append(d)
    inventory.append(dict(source=str(p.relative_to(root)), declarations=entries))
    forbidden += re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', body)
queries = [d['name'] for d in public]
assert len(queries) == len(set(queries)) == 18 and len(private) == 1 and not forbidden
audit = ev / 'AxiomAudit.lean'
audit.write_text('import ActualBothStrongDeformations\n' + ''.join('#print axioms ' + n + '\n' for n in queries))
config = ev / 'environment.json'
config.write_text(json.dumps(dict(LEAN_PATH=os.pathsep.join([str(obj)] + base), source_search_paths=list(map(str, search)), preliminary_new_objects_removed=True), indent=2) + '\n')
(ev / 'old-cache-reuse.json').write_text(json.dumps(cache, indent=2) + '\n')
(ev / 'inventory.json').write_text(json.dumps(inventory, indent=2) + '\n')
source_freeze = {str(p.relative_to(root)): sha(p) for p in sources}
(work / 'source-freeze.json').write_text(json.dumps(source_freeze, indent=2) + '\n')
packages = [p for p in (project / '.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]
for d in [project, root / 'stable435/differential-geometry'] + packages:
    for name in ['lakefile.toml', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain']:
        if (d / name).is_file(): seen.add((d / name).resolve())
for p in [Path(__file__).resolve(), tool, root / 'research/build435stable/verify-current.py', audit, config, ev / 'old-cache-reuse.json', ev / 'inventory.json', work / 'source-freeze.json', peer / 'verification.json', peer / 'freeze-input.json', peer / 'hashes-after.json', peer.parent / 'REPORT.md']:
    seen.add(p.resolve())
hashes = lambda: {str(p.relative_to(root)): sha(p) for p in sorted(seen)}
before = hashes(); (ev / 'hashes-before.json').write_text(json.dumps(before, indent=2) + '\n')
print('preflight', headers, 'headers', len(cache), 'old objects', len(before), 'hashes', flush=True)
env = os.environ.copy(); env['LEAN_PATH'] = json.loads(config.read_text())['LEAN_PATH']
runs = []
for p in sources + [audit]:
    cmd = [str(tool), '--root=' + str(p.parent), str(p)]
    if p in sources: cmd += ['-o', str(obj / (p.stem + '.olean'))]
    r = subprocess.run(cmd, cwd=project, env=env, capture_output=True, text=True)
    log = r.stdout + r.stderr; (ev / (p.stem + '-fresh.log')).write_text(log)
    runs.append(dict(stage=p.stem, command=cmd, exit_code=r.returncode, diagnostic_bytes=len(log.encode()), warnings=log.count('warning:')))
    print(p.stem, r.returncode, len(log.encode()), flush=True)
    if r.returncode: print(log, flush=True); break
log = (ev / 'AxiomAudit-fresh.log').read_text() if len(runs) == 4 else ''
blocks = re.findall(r"^'([^']+)' (depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)", log, re.M)
by_name = {n: sorted(a.strip() for a in re.search(r'\[([^\]]*)\]', s)[1].split(',') if a.strip()) if '[' in s else [] for n, s in blocks}
after = hashes(); (ev / 'hashes-after.json').write_text(json.dumps(after, indent=2) + '\n')
(ev / 'axioms-by-declaration.json').write_text(json.dumps(by_name, indent=2) + '\n')
passed = len(runs) == 4 and all(r['exit_code'] == 0 and not r['warnings'] for r in runs) and all(not r['diagnostic_bytes'] for r in runs[:3]) and list(by_name) == queries and all(set(v) <= {'propext', 'Classical.choice', 'Quot.sound'} for v in by_name.values()) and before == after
result = dict(sources=source_freeze, source_count=3, public_count=18, private_helper_count=1, all_public_queries=queries, runs=runs, actual_import_header_source_count=headers, implicit_Init_closure_included=True, reused_old_object_count=len(cache), reused_independent_research_objects=sum(d['path'].startswith('research/') for d in cache.values()), tracked_hash_count=len(before), hashes_unchanged=before == after, forbidden_tokens=forbidden, unresolved_imports=sorted(unresolved), missing_old_objects=missing, preliminary_new_objects_removed=True, scope='Actual original-hypotheses cap and both end-fixed proper strong deformation retractions on the same literal W. Both retractions are exact and both whole closed-time cylinder maps are proper. Smoothing, proper handle product and original Poincare conclusion remain unproved.', recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(), toolchain=subprocess.check_output([str(tool), '--version'], text=True).strip(), full_original_theorem_proved=False, submitted=False)
result['pass'] = passed
(ev / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
print('FINAL', passed, flush=True)
raise SystemExit(0 if passed else 1)
