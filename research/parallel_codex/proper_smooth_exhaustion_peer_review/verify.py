"""Independent fresh2/all-public review; immutable accepted prerequisite objects."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess, sys, time
sys.dont_write_bytecode = True
PEER = Path(__file__).resolve().parent
ROOT = PEER.parents[2]
W = PEER.parent / 'proper_smooth_exhaustion'
EV = PEER / 'evidence'
OBJ = EV / 'objects'
EV.mkdir(exist_ok=True)
OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()), 'Preserve completed independent objects.'
def sha(p):
    h = hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda: f.read(1048576), b''): h.update(b)
    return h.hexdigest()
def rel(p): return str(p.relative_to(ROOT))
def save(n, v): (EV / n).write_text(json.dumps(v, indent=2, ensure_ascii=False) + '\n')
def status(stage, **k):
    save('status.json', dict(stage=stage, utc=datetime.datetime.now(datetime.timezone.utc).isoformat(), **k))
    print(stage, k, flush=True)
freeze = json.loads((W / 'source-freeze.json').read_text())
static = json.loads((W / 'FINAL_ARTIFACT_FREEZE.json').read_text())
assert all(sha(W / p) == h for p, h in static.items())
sources = [ROOT / p for p in freeze]
names = [p.stem for p in sources]
assert len(sources) == 2 and all(sha(ROOT / p) == h for p, h in freeze.items())
author = json.loads((W / 'evidence/verification.json').read_text())
assert author['pass'] and author['public_count'] == 3
cfg = json.loads((W / 'environment.json').read_text())
TOOL = Path(cfg['tool'])
base = [p for p in cfg['LEAN_PATH'].split(os.pathsep) if Path(p).resolve() != (W / 'objects').resolve()]
assert all('_peer_review/evidence/objects' in p or '/research/' not in p for p in base)
fallbacks = [(p, n) for p in base for n in names if (Path(p) / (n + '.olean')).exists()]
assert not fallbacks
env = os.environ.copy()
env.pop('LEAN_SYSROOT', None)
env['LEAN_PATH'] = os.pathsep.join([str(OBJ)] + base)
search = list(map(Path, cfg['source_search_paths']))
spec = importlib.util.spec_from_file_location('proper_smooth_peer_parser', ROOT / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
clean = parser.without_comments
def imports(p):
    out = []
    prelude = False
    for raw in clean(p.read_text()).splitlines():
        line = raw.strip()
        if not line or line == 'module': continue
        if line == 'prelude': prelude = True; continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not m: break
        out.extend(m[1].split())
    if not prelude and 'Init' not in out: out.insert(0, 'Init')
    return out
resolved = {}
seen = set()
def resolve(n):
    if n in resolved: return
    q = Path(*n.split('.')).with_suffix('.lean')
    p = next((d / q for d in search if (d / q).is_file()), None)
    assert p is not None, ('Unresolved true header', n)
    resolved[n] = p.resolve()
    seen.add(p.resolve())
    for dep in imports(p): resolve(dep)
status('resolving-real-headers-with-implicit-Init')
for n in names: resolve(n)
assert 'Init' in resolved
cache = {}
oldhash = {}
reviewed = {}
controls = [Path(__file__), ROOT / 'research/build435stable/verify-current.py', TOOL,
            W / 'environment.json', W / 'source-freeze.json', W / 'FINAL_ARTIFACT_FREEZE.json',
            W / 'verify.py', W / 'HANDOFF.md', W / 'evidence/verification.json']
for n, p in sorted(resolved.items()):
    if n in names: continue
    op = Path(*n.split('.')).with_suffix('.olean')
    selected = next((Path(b) / op for b in base if (Path(b) / op).is_file()), None)
    assert selected is not None, ('Missing selected old object', n)
    target = selected.resolve()
    d = dict(source=rel(p), source_sha256=sha(p), selected_path=rel(selected), object=rel(target), sha256=sha(target))
    if target.is_relative_to(ROOT / 'research'):
        peer = selected.parent.parent.parent
        assert peer.name.endswith('_peer_review')
        vf = peer / 'evidence/verification.json'
        v = json.loads(vf.read_text())
        assert v['pass'] and v['sources'][rel(p)] == sha(p)
        run = next(r for r in v['runs'] if r['stage'] == n)
        command = run['command']
        output = Path(command[command.index('-o') + 1])
        assert run['exit_code'] == run['diagnostic_bytes'] == run['warnings'] == 0
        assert output.resolve() == target
        logfile = peer / 'evidence' / (n + '.log')
        assert logfile.exists() and logfile.stat().st_size == 0
        d.update(status='Accepted independently reviewed exact source and successful fresh output',
                 independent_evidence=rel(vf), successful_compile_run=run,
                 independent_empty_log=rel(logfile))
        reviewed[n] = d
        controls += [vf, peer / 'REPORT.md', peer / 'evidence/hashes-after.json', logfile]
    else:
        d['status'] = 'Unchanged package/reference/canonical/toolchain cache; not rebuilt'
    artifacts = sorted(set([target] + list(target.parent.glob(target.name + '.*')) + list(target.parent.glob(target.stem + '.ir*'))))
    d['loader_artifacts'] = []
    for a in artifacts:
        oldhash[rel(a)] = sha(a)
        d['loader_artifacts'].append(dict(path=rel(a), sha256=sha(a)))
    cache[n] = d
save('resolved-real-headers.json', {n: rel(p) for n, p in sorted(resolved.items())})
save('cache-provenance.json', cache)
save('reviewed-research-provenance.json', reviewed)
save('selected-cache-sidecars-before.json', oldhash)
pattern = re.compile(r'^(?:@\[[^\n]*?\]\s*)*(?P<private>private\s+)?(?:(?:noncomputable|public|protected)\s+)*(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)')
public = []
private = []
inventory = {}
for p in sources:
    body = clean(p.read_text())
    assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', body)
    assert re.findall(r'^namespace\s+(\S+)', body, re.M) == ['Poincare4D.ProperSmoothExhaustion']
    ds = []
    for ln, line in enumerate(body.splitlines(), 1):
        if not (m := pattern.match(line.strip())): continue
        name = 'Poincare4D.ProperSmoothExhaustion.' + m['name']
        d = dict(kind=m['kind'], name=name, private=bool(m['private']), line=ln)
        ds.append(d)
        (private if d['private'] else public).append(name)
    inventory[rel(p)] = ds
assert len(public) == len(set(public)) == 3 and not private
save('source-declarations.json', inventory)
config = EV / 'environment.json'
config.write_text(json.dumps(dict(LEAN_PATH=env['LEAN_PATH'], source_search_paths=list(map(str, search)),
    cwd=cfg['cwd'], tool=str(TOOL), new_author_objects_excluded=True, new_source_fallbacks=fallbacks), indent=2) + '\n')
controls += [config]
packages = [p for p in (ROOT / 'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]
for directory in [ROOT / 'stable435/formal', ROOT / 'stable435/differential-geometry'] + packages:
    for n in ['lakefile.toml', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain']:
        if (directory / n).is_file(): controls.append(directory / n)
controls += [W / p for p in static]
seen.update(p.resolve() for p in controls)
def hashes(): return {rel(p): sha(p) for p in sorted(seen)}
before = hashes()
save('source-config-before.json', before)
status('fresh-compilation', sources=2, scanned_public=3, headers=len(resolved), reused_research=len(reviewed), old_artifacts=len(oldhash))
runs = []
def run(label, p, output=None):
    command = [str(TOOL), '--root=' + str(p.parent), str(p)]
    if output is not None: command += ['-o', str(output)]
    start = time.monotonic()
    r = subprocess.run(command, cwd=cfg['cwd'], env=env, capture_output=True, text=True)
    log = r.stdout + r.stderr
    (EV / (label + '.log')).write_text(log)
    rec = dict(stage=label, exit_code=r.returncode, diagnostic_bytes=len(log.encode()), warnings=log.count('warning:'), command=command, seconds=round(time.monotonic() - start, 3))
    runs.append(rec)
    save('runs.json', runs)
    print(label, r.returncode, len(log.encode()), flush=True)
    if r.returncode: print(log, flush=True); status('FAILED', module=label); raise SystemExit(r.returncode)
    return log
for p in sources: run(p.stem, p, OBJ / (p.stem + '.olean'))
probe = EV / 'DeclarationInventory.lean'
probe.write_text('import ActualCappedSmoothExhaustion\n\nopen Lean Elab Command in\nrun_cmd do\n  let env ← getEnv\n  let targets : Array Name := #[' + ', '.join('`' + n for n in names) + ']\n  for (n, _) in env.constants.toList do\n    if let some idx := env.getModuleIdxFor? n then\n      let m := env.header.moduleNames[idx.toNat]!\n      if targets.contains m then\n        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}"\n')
decllog = run('DeclarationInventory', probe)
compiled = []
actual = []
for line in decllog.splitlines():
    if not line.startswith('DECL\t'): continue
    _, module, n, internal, priv = line.split('\t')
    d = dict(module=module, name=n, internal_detail=internal == 'true', private=priv == 'true')
    compiled.append(d)
    if not d['internal_detail'] and not d['private']: actual.append(n)
extra = sorted(set(actual) - set(public))
missing = sorted(set(public) - set(actual))
assert not missing
save('compiled-declarations.json', compiled)
save('generated-public-census.json', dict(source_scanned=public, compiled_semantic_public=sorted(actual), extra_generated_semantic_public=extra, missing_public=missing))
queries = public + extra
audit = EV / 'AxiomAudit.lean'
audit.write_text('import ActualCappedSmoothExhaustion\n' + ''.join('#print axioms ' + n + '\n' for n in queries))
probe_audit_before = {rel(p): sha(p) for p in [probe, audit]}
axlog = run('AxiomAudit', audit)
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", axlog, re.M)
blocks = re.findall(r"^'([^']+)' (depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)", axlog, re.M)
by_name = {n: sorted(a.strip() for a in re.search(r'\[([^\]]*)\]', s)[1].split(',') if a.strip()) if '[' in s else [] for n, s in blocks}
save('axioms-by-declaration.json', by_name)
status('rechecking-all-headers-config-cache-and-sidecars')
after = hashes()
oldafter = {p: sha(ROOT / p) for p in oldhash}
save('source-config-after.json', after)
save('selected-cache-sidecars-after.json', oldafter)
probe_audit_after = {rel(p): sha(p) for p in [probe, audit]}
save('probe-audit-hashes.json', dict(before=probe_audit_before, after=probe_audit_after))
save('fresh-object-hashes.json', {rel(p): sha(p) for p in OBJ.rglob('*') if p.is_file()})
unchanged = before == after and oldhash == oldafter and probe_audit_before == probe_audit_after
passed = (len(runs) == 4 and all(r['exit_code'] == r['warnings'] == 0 for r in runs)
          and all(r['diagnostic_bytes'] == 0 for r in runs[:2]) and reported == queries
          and all(set(v) <= {'propext', 'Classical.choice', 'Quot.sound'} for v in by_name.values())
          and unchanged and all(sha(ROOT / p) == h for p, h in freeze.items()))
v = dict(source_count=2, source_scanned_public_count=len(public), public_count=len(queries), private_helper_count=0,
         sources=freeze, all_public_queries=queries, generated_semantic_public=extra, runs=runs,
         axioms_by_declaration=by_name, actual_import_header_source_count=len(resolved), implicit_Init_closure_included=True,
         reused_old_object_count=len(cache), reused_independent_research_object_count=len(reviewed),
         selected_loader_artifact_count=len(oldhash), header_config_hash_count=len(before),
         all_distinct_tracked_hash_count=len(set(before) | set(oldhash) | set(probe_audit_before)),
         hashes_unchanged=unchanged, author_new_objects_excluded=True, new_source_object_fallbacks=fallbacks,
         forbidden_tokens=[], unresolved_imports=[], missing_objects=[], source_patches=[], independent_review=True,
         full_original_theorem_proved=False,
         scope='Independent fresh own2/all-public, complete new mathematical source review; accepted independent old research objects and other cached bodies reused with all true headers and loader artifacts hashed. No full dependency rebuild.',
         toolchain=subprocess.check_output([str(TOOL), '--version'], text=True).strip(),
         recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
v['pass'] = passed
save('verification.json', v)
status('PASS' if passed else 'FAIL', sources=2, public=len(queries), hashes_unchanged=unchanged)
raise SystemExit(0 if passed else 1)
