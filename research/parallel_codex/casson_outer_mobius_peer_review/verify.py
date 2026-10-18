"""Fresh single-source Mobius strip gate, reusing identified Mathlib cache from A7 independent provenance."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess, sys, time
sys.dont_write_bytecode = True
REVIEW = Path(__file__).resolve().parent
W = REVIEW.with_name('casson_normal_product')
ROOT = W.parents[2]
PEER = W.with_name('casson_page_round7_peer_review')
EV = REVIEW / 'evidence'
OBJ = EV / 'objects'
EV.mkdir(exist_ok=True)
OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()), 'Preserve prior evidence; use an explicit new attempt.'
TOOL = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
names = ['OuterMobius']
sources = [W / (n + '.lean') for n in names]
def sha(p):
    h = hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda: f.read(1048576), b''): h.update(b)
    return h.hexdigest()
def rel(p): return str(p.relative_to(ROOT))
def save(name, value): (EV / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')
freeze = json.loads((REVIEW / 'source-freeze.json').read_text())
assert {rel(p): sha(p) for p in sources} == freeze
prior = json.loads((PEER / 'evidence/verification.json').read_text())
assert prior['pass'] and (PEER / 'REPORT.md').is_file()
old = json.loads((PEER / 'evidence/cache-provenance.json').read_text())
prior_objects = json.loads((PEER / 'evidence/fresh-object-hashes.json').read_text())
cfg = json.loads((PEER / 'evidence/environment.json').read_text())
AUTHOR = REVIEW.with_name('casson_outer_mobius')
additional = json.loads((AUTHOR / 'additional-library-builds.json').read_text())
base = [str(AUTHOR / 'prerequisite-objects')] + cfg['LEAN_PATH'].split(os.pathsep)
assert all(not (Path(b) / (n + '.olean')).exists() for b in base for n in names)
search = [W] + list(map(Path, cfg['source_search_paths']))
env = os.environ.copy()
env.pop('LEAN_SYSROOT', None)
env['LEAN_PATH'] = os.pathsep.join([str(OBJ)] + base)
sp = importlib.util.spec_from_file_location('outer_mobius_parser', ROOT / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(sp)
sp.loader.exec_module(parser)
clean = parser.without_comments
def imports(p):
    out, prelude = [], False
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
def resolve(n):
    if n in resolved: return
    fragment = Path(*n.split('.')).with_suffix('.lean')
    p = next((d / fragment for d in search if (d / fragment).is_file()), None)
    assert p is not None, ('Unresolved actual header', n)
    resolved[n] = p.resolve()
    for dep in imports(p): resolve(dep)
for n in names: resolve(n)
assert 'Init' in resolved
tracked = set(resolved.values())
cache, accepted_a7 = {}, []
for n, p in sorted(resolved.items()):
    if n in names: continue
    fragment = Path(*n.split('.')).with_suffix('.olean')
    obj = next((Path(b) / fragment for b in base if (Path(b) / fragment).is_file()), None)
    assert obj is not None, ('Missing cache', n)
    target = obj.resolve()
    if rel(p) in prior['sources']:
        assert sha(p) == prior['sources'][rel(p)]
        assert obj.parent == PEER / 'evidence/objects'
        assert sha(target) == prior_objects[rel(target)]
        run = next(r for r in prior['runs'] if r['stage'] == n)
        assert run['exit_code'] == 0 and Path(run['command'][-1]).resolve() == target
        accepted_a7.append(n)
    elif n in additional:
        d = additional[n]
        assert rel(p) == d['source'] and sha(p) == d['source_sha256']
        assert rel(obj) == d['selected_path'] and sha(target) == d['sha256']
        assert d['exit_code'] == d['diagnostic_bytes'] == 0
        assert Path(d['command'][-1]).resolve() == target
    else:
        d = old[n]
        assert rel(p) == d['source'] and sha(p) == d['source_sha256']
        assert obj.resolve() == (ROOT / d['selected_path']).resolve() and sha(target) == d['sha256']
    artifacts = sorted(set([target] + list(target.parent.glob(target.name + '.*')) + list(target.parent.glob(target.stem + '.ir*'))))
    if rel(p) not in prior['sources'] and n not in additional:
        assert {rel(a): sha(a) for a in artifacts} == {a['path']: a['sha256'] for a in old[n]['artifacts']}
    tracked.update(artifacts)
    cache[n] = dict(source=rel(p), source_sha256=sha(p), selected_path=rel(obj), sha256=sha(target), artifacts=[rel(a) for a in artifacts])
save('cache-reuse.json', cache)
save('resolved-real-headers.json', {n: rel(p) for n, p in resolved.items()})
save('environment.json', dict(LEAN_PATH=env['LEAN_PATH'], source_search_paths=list(map(str, search)), new_source_fallbacks=[]))
pattern = re.compile(r'^(?:@\[[^\n]*?\]\s*)*(?P<private>private\s+)?(?:(?:noncomputable|public|protected)\s+)*(?:theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)', re.M)
public, private, inventory = [], [], {}
for p in sources:
    body = clean(p.read_text())
    namespaces = re.findall(r'^namespace\s+(\S+)', body, re.M)
    assert len(namespaces) == 1
    assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', body)
    entries = []
    for m in pattern.finditer(body):
        name = namespaces[0] + '.' + m['name']
        (private if m['private'] else public).append(name)
        entries.append(dict(name=name, private=bool(m['private'])))
    inventory[rel(p)] = entries
assert len(public) == len(set(public))
save('declarations.json', inventory)
packages = [p for p in (ROOT / 'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]
for d in [ROOT / 'stable435/formal', ROOT / 'stable435/differential-geometry'] + packages:
    for n in ['lakefile.toml', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain']:
        if (d / n).is_file(): tracked.add((d / n).resolve())
tracked.update([Path(__file__).resolve(), TOOL, REVIEW / 'source-freeze.json', ROOT / 'research/build435stable/verify-current.py', PEER / 'REPORT.md', PEER / 'REVIEW_FREEZE.json', PEER / 'evidence/verification.json', PEER / 'evidence/cache-provenance.json', PEER / 'evidence/fresh-object-hashes.json', EV / 'environment.json', EV / 'declarations.json'])
def hashes(): return {rel(p): sha(p) for p in sorted(tracked)}
before = hashes()
save('hashes-before.json', before)
print('fresh independent gate', len(sources), 'sources', len(public), 'public', len(resolved), 'headers', len(before), 'hashes', flush=True)
runs = []
def run(p, output=None):
    cmd = [str(TOOL), '--root=' + str(p.parent), str(p)]
    if output is not None: cmd += ['-o', str(output)]
    start = time.monotonic()
    r = subprocess.run(cmd, cwd=ROOT / 'stable435/formal', env=env, capture_output=True, text=True)
    log = r.stdout + r.stderr
    (EV / (p.stem + '.log')).write_text(log)
    runs.append(dict(stage=p.stem, command=cmd, exit_code=r.returncode, warnings=log.count('warning:'), diagnostic_bytes=len(log.encode()), seconds=round(time.monotonic()-start, 3)))
    save('runs.json', runs)
    print(p.stem, r.returncode, len(log.encode()), flush=True)
    if r.returncode: print(log, flush=True); raise SystemExit(r.returncode)
    return log
for p in sources: run(p, OBJ / (p.stem + '.olean'))
probe = EV / 'DeclarationInventory.lean'
probe.write_text('import OuterMobius\nopen Lean Elab Command in\nrun_cmd do\n  let env ← getEnv\n  let targets : Array Name := #[' + ', '.join('`' + n for n in names) + ']\n  for (n, _) in env.constants.toList do\n    if let some idx := env.getModuleIdxFor? n then\n      let m := env.header.moduleNames[idx.toNat]!\n      if targets.contains m then\n        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}"\n')
compiled, actual = [], []
for line in run(probe).splitlines():
    if not line.startswith('DECL\t'): continue
    _, mod, n, internal, priv = line.split('\t')
    compiled.append(dict(module=mod, name=n, internal=internal, private=priv))
    if internal == priv == 'false': actual.append(n)
assert set(public) <= set(actual)
extra = sorted(set(actual) - set(public))
queries = public + extra
save('compiled-declarations.json', compiled)
audit = EV / 'AxiomAudit.lean'
audit.write_text('import OuterMobius\n' + ''.join('#print axioms ' + n + '\n' for n in queries))
axlog = run(audit)
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", axlog, re.M)
axioms = sorted({x.strip() for a in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', axlog) for x in a.split(',') if x.strip()})
after = hashes()
save('hashes-after.json', after)
save('fresh-object-hashes.json', {rel(p): sha(p) for p in sorted(OBJ.rglob('*')) if p.is_file()})
passed = (len(runs) == 3 and all(r['exit_code'] == r['warnings'] == 0 for r in runs) and all(r['diagnostic_bytes'] == 0 for r in runs[:1]) and reported == queries and set(axioms) <= {'Classical.choice', 'Quot.sound', 'propext'} and before == after)
v = dict(source_count=1, public_count=len(queries), source_scanned_public_count=len(public), private_helper_count=len(private), all_public_queries=queries, generated_public=extra, sources=freeze, runs=runs, axioms=axioms, actual_header_source_count=len(resolved), implicit_Init_included=True, accepted_A7_modules=accepted_a7, reused_old_module_count=len(cache), tracked_hash_count=len(before), hashes_unchanged=before == after, independent_review=True, full_original_theorem_proved=False, toolchain=subprocess.check_output([str(TOOL), '--version'], text=True).strip(), recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
v['pass'] = passed
save('verification.json', v)
print('FINAL', passed, flush=True)
raise SystemExit(0 if passed else 1)
