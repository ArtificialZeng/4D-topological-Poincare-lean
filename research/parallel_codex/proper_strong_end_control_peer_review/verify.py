"""Independent whole-source rebuild and axiom audit of the frozen two consumers."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess, sys, time
sys.dont_write_bytecode = True
PEER = Path(__file__).resolve().parent
ROOT = PEER.parents[2]
AUTHOR = PEER.with_name('proper_strong_end_control')
EV = PEER / 'evidence'
OBJ = EV / 'objects'
EV.mkdir(exist_ok=True)
OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()), 'Do not overwrite completed evidence.'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
expected = {
 'research/parallel_codex/proper_strong_end_control/ActualStrongEndControl.lean': '0e3d5f0e0d3d5c0355fdc3547502e715cebd55f0eb677d9abbfad8a741de4eae',
 'research/parallel_codex/proper_strong_end_control/StrongSmoothEndControl.lean': '49735a85d8808dab897bda84565ac8dcfe4727fe943b6b67bc824dfcdd0c172d'}
sources = [ROOT / n for n in expected]
targets = {p.stem for p in sources}
av = json.loads((AUTHOR / 'evidence/verification.json').read_text())
assert av['pass'] and av['sources'] == expected
assert json.loads((AUTHOR / 'source-freeze.json').read_text()) == expected
assert all(sha(ROOT / n) == h for n, h in expected.items())
cfg = json.loads((AUTHOR / 'environment.json').read_text())
tool = Path(cfg['tool'])
base = [Path(p) for p in cfg['LEAN_PATH'].split(os.pathsep) if not Path(p).is_relative_to(AUTHOR)]
assert all('_peer_review/evidence/objects' in str(p) or '/research/' not in str(p) for p in base)
fallbacks = [str(p / (n + '.olean')) for p in base for n in targets if (p / (n + '.olean')).exists()]
assert not fallbacks
search = list(map(Path, cfg['source_search_paths']))
spec = importlib.util.spec_from_file_location('strong_consumer_header_parser', ROOT / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
clean = parser.without_comments
def imports(p):
    result = []
    for line in clean(p.read_text()).splitlines():
        line = line.strip()
        if not line or line in ('module', 'prelude'): continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not m: break
        result.extend(m[1].split())
    return result
seen, resolved = set(), {}
def visit(p):
    p = p.resolve()
    if p in seen: return
    seen.add(p)
    for n in imports(p):
        rel = Path(*n.split('.')).with_suffix('.lean')
        matches = [d / rel for d in search if (d / rel).is_file()]
        assert matches, (p, n)
        resolved[n] = matches[0].resolve()
        visit(matches[0])
init = tool.parent.parent / 'src/lean/Init.lean'
resolved['Init'] = init.resolve()
visit(init)
for p in sources: visit(p)
header_count = len(seen)
cache, reviewed, review_dirs = {}, {}, set()
author_cache = json.loads((AUTHOR / 'evidence/cache-reuse.json').read_text())
for name, source in sorted(resolved.items()):
    if name in targets: continue
    rel = Path(*name.split('.')).with_suffix('.olean')
    matches = [b / rel for b in base if (b / rel).is_file()]
    assert matches, name
    obj = matches[0]
    d = dict(source=str(source.relative_to(ROOT)), source_sha256=sha(source),
             path=str(obj.relative_to(ROOT)), sha256=sha(obj))
    assert all(d[k] == author_cache[name][k] for k in d), name
    if '/research/' in str(obj):
        review_dir = obj.parent.parent.parent
        assert review_dir.name.endswith('_peer_review')
        vfile = review_dir / 'evidence/verification.json'
        v = json.loads(vfile.read_text())
        assert v['pass'] and v['sources'][d['source']] == d['source_sha256']
        run = next(r for r in v['runs'] if r['stage'] == name)
        assert run['exit_code'] == 0 and run['command'][-1] == str(obj)
        d['independent_evidence'] = str(vfile.relative_to(ROOT))
        reviewed[name] = d
        review_dirs.add(review_dir)
    cache[name] = d
    seen.add(obj.resolve())
assert set(cache) == set(author_cache)
assert header_count == 6181 and len(cache) == 6179 and len(reviewed) == 31
queries = ['Poincare4D.ProperStrongEndControl.exists_actual_strong_controlled_ends',
           'Poincare4D.ProperStrongEndControl.exists_actual_strong_smooth_controlled_barriers']
inventory = []
for p, query in zip(sources, queries):
    body = clean(p.read_text())
    decls = re.findall(r'^(?:private\s+|noncomputable\s+|public\s+)*(theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(\S+)', body, re.M)
    assert decls == [('theorem', query.rsplit('.', 1)[1])]
    assert re.findall(r'^namespace\s+(\S+)', body, re.M) == ['Poincare4D.ProperStrongEndControl']
    assert not re.search(r'\b(sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', body)
    inventory.append(dict(source=str(p.relative_to(ROOT)), sha256=sha(p), declarations=[query], imports=imports(p)))
audit = EV / 'AxiomAudit.lean'
audit.write_text('import StrongSmoothEndControl\n' + ''.join('#print axioms ' + n + '\n' for n in queries))
def save(name, value):
    p = EV / name
    p.write_text(json.dumps(value, indent=2) + '\n')
    return p
environment = dict(LEAN_PATH=os.pathsep.join(map(str, [OBJ] + base)), tool=str(tool),
                   source_search_paths=list(map(str, search)), author_new_objects_excluded=True,
                   new_source_object_fallbacks=fallbacks)
controls = [Path(__file__), audit, tool, ROOT / 'research/build435stable/verify-current.py']
controls += [save('environment.json', environment), save('inventory.json', inventory),
             save('cache-reuse.json', cache), save('resolved-header-sources.json',
                {n: str(p.relative_to(ROOT)) for n, p in sorted(resolved.items())})]
controls += [AUTHOR / n for n in ['environment.json', 'source-freeze.json', 'verify.py', 'HANDOFF.md',
    'PROGRESS.json', 'FINAL_ARTIFACT_FREEZE.json', 'evidence/verification.json',
    'evidence/hashes-before.json', 'evidence/hashes-after.json']]
for d in review_dirs:
    controls += [d / n for n in ['REPORT.md', 'evidence/verification.json', 'evidence/hashes-after.json']]
project = ROOT / 'stable435/formal'
for d in [project, ROOT / 'stable435/differential-geometry'] + list((project / '.lake/packages').iterdir()):
    if not d.is_dir(): continue
    for n in ['lakefile.toml', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain']:
        if (d / n).is_file(): controls.append(d / n)
seen.update(p.resolve() for p in controls)
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in sorted(seen)}
before = hashes()
save('hashes-before.json', before)
print('Independent preflight', header_count, len(cache), len(reviewed), len(before), flush=True)
env = os.environ.copy()
env['LEAN_PATH'] = environment['LEAN_PATH']
runs = []
for p in sources + [audit]:
    cmd = [str(tool), '--root=' + str(p.parent), str(p)]
    if p in sources: cmd += ['-o', str(OBJ / (p.stem + '.olean'))]
    start = time.monotonic()
    r = subprocess.run(cmd, cwd=project, env=env, capture_output=True, text=True)
    log = r.stdout + r.stderr
    (EV / (p.stem + '.log')).write_text(log)
    runs.append(dict(stage=p.stem, command=cmd, exit_code=r.returncode,
                     diagnostic_bytes=len(log.encode()), warnings=log.count('warning:'),
                     seconds=round(time.monotonic()-start, 3)))
    print(p.stem, r.returncode, len(log.encode()), flush=True)
    if r.returncode: print(log, flush=True); break
log = (EV / 'AxiomAudit.log').read_text() if len(runs) == 3 else ''
blocks = re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log, re.M)
axioms = {n: sorted(a.strip() for a in values.split(',') if a.strip()) for n, values in blocks}
after = hashes()
save('hashes-after.json', after)
passed = (len(runs) == 3 and all(r['exit_code'] == 0 and r['warnings'] == 0 for r in runs)
          and all(r['diagnostic_bytes'] == 0 for r in runs[:2]) and [n for n, _ in blocks] == queries
          and all(axioms[n] == ['Classical.choice', 'Quot.sound', 'propext'] for n in queries)
          and before == after and all(sha(ROOT/n) == h for n,h in expected.items()))
verification = dict(source_count=2, public_count=2, private_helper_count=0, sources=expected,
    all_public_queries=queries, axioms_by_declaration=axioms, runs=runs,
    actual_import_header_source_count=header_count, implicit_Init_closure_included=True,
    reused_old_object_count=len(cache), reused_independent_research_object_count=len(reviewed),
    tracked_hash_count=len(before), hashes_unchanged=before==after,
    author_new_objects_excluded=True, new_source_object_fallbacks=fallbacks,
    source_semantics_reviewed=True, full_original_theorem_proved=False,
    toolchain=subprocess.check_output([str(tool), '--version'], text=True).strip(),
    recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
verification['pass'] = passed
save('verification.json', verification)
print('FINAL', passed, flush=True)
raise SystemExit(0 if passed else 1)
