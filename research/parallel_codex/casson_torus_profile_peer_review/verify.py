"""Independent whole closed normal-profile review; fresh target excluded from all old fallback paths."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess, sys, time
sys.dont_write_bytecode = True
REVIEW = Path(__file__).resolve().parent
W = REVIEW.with_name('casson_torus_profile')
ROOT = W.parents[2]
PEER = W.with_name('casson_page_round7_peer_review')
EV = REVIEW / 'evidence'
OBJ = EV / 'objects'
EV.mkdir(exist_ok=True)
OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()), 'Preserve prior evidence; use an explicit new attempt.'
TOOL = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
names = ['TorusNormalProfile']
sources = [W / (n + '.lean') for n in names]
def sha(p):
    h = hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda: f.read(1048576), b''): h.update(b)
    return h.hexdigest()
def rel(p): return str(p.relative_to(ROOT))
def save(name, value): (EV / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')
freeze = json.loads((W / 'source-freeze.json').read_text())
assert {rel(p): sha(p) for p in sources} == freeze
authorfile=W/'evidence/verification.json'
author=json.loads(authorfile.read_text()); assert author['pass'] and author['sources']==freeze and author['public_count']==2
cfg = json.loads((W / 'environment.json').read_text())
reviews = [W.with_name(n) for n in ['casson_port_charts_peer_review','casson_page_round7_peer_review','casson_outer_mobius_peer_review','casson_normal_product_peer_review','casson_disk_extension_peer_review','casson_normal_neighborhood_peer_review','casson_normal_cell_peer_review','casson_torus_coordinates_peer_review','casson_torus_cell_peer_review']]
histories, reviewed = [], {}
for p in reviews:
    v = json.loads((p/'evidence/verification.json').read_text()); assert v['pass'] and (p/'REPORT.md').is_file()
    hashfile = next(f for f in [p/'evidence/hashes-after.json',p/'evidence/selected-cache-sidecars-after.json'] if f.exists())
    hs = json.loads(hashfile.read_text())
    cachefile = next(f for f in [p/'evidence/cache-reuse.json',p/'evidence/cache-provenance.json'] if f.exists())
    histories.append((p,json.loads(cachefile.read_text()),hs))
    fh = json.loads((p/'evidence/fresh-object-hashes.json').read_text())
    for sr, sh in v['sources'].items():
        mod = Path(sr).stem
        ob = p/'evidence/objects'/(mod+'.olean')
        assert ob.exists() and fh[rel(ob)] == sha(ob)
        reviewed[mod]=(sr,sh,ob,fh[rel(ob)],p)
base = cfg['LEAN_PATH'].split(os.pathsep)[1:]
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
    artifacts = sorted(set([target] + list(target.parent.glob(target.name + '.*')) + list(target.parent.glob(target.stem + '.ir*'))))
    if n in reviewed:
        sr,sh,ob,oh,rp=reviewed[n]
        assert rel(p)==sr and sha(p)==sh and target==ob.resolve() and sha(target)==oh
        accepted_a7.append(n)
        origin=rel(rp/'evidence/verification.json')
    else:
        candidates=[(rp,c[n],hs) for rp,c,hs in histories if n in c and c[n]['source']==rel(p) and c[n]['source_sha256']==sha(p) and (ROOT/c[n]['selected_path']).resolve()==target and c[n]['sha256']==sha(target)]
        if candidates:
            rp,d,hs=candidates[0]
            assert all(rel(x) in hs and sha(x)==hs[rel(x)] for x in artifacts), ('Historical sidecar mismatch',n)
            origin=rel(rp/'evidence/verification.json')
        else:
            assert not target.is_relative_to(ROOT/'research'), ('Unreviewed research object',n,target)
            assert p.is_relative_to(ROOT/'stable435') or p.is_relative_to(ROOT/'toolchains'), ('Unpinned source',n,p)
            origin='read-only pinned library/canonical snapshot; not newly rebuilt'
    tracked.update(artifacts)
    cache[n] = dict(source=rel(p), source_sha256=sha(p), selected_path=rel(obj), sha256=sha(target), artifacts=[rel(a) for a in artifacts],accepted_history=origin)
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
tracked.update([authorfile,W/'HANDOFF.md',W/'REPORT.md',REVIEW/'REVIEW_FREEZE.json',W/'environment.json',W/'INPUT_FREEZE.json',Path(__file__).resolve(),TOOL,W/'source-freeze.json',ROOT/'research/build435stable/verify-current.py',EV/'environment.json',EV/'declarations.json'])
for p in reviews:
    tracked.update([p/'REPORT.md',p/'evidence/verification.json',p/'evidence/fresh-object-hashes.json',next(f for f in [p/'evidence/hashes-after.json',p/'evidence/selected-cache-sidecars-after.json'] if f.exists())])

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
probe.write_text('import TorusNormalProfile\nopen Lean Elab Command in\nrun_cmd do\n  let env ← getEnv\n  let targets : Array Name := #[' + ', '.join('`' + n for n in names) + ']\n  for (n, _) in env.constants.toList do\n    if let some idx := env.getModuleIdxFor? n then\n      let m := env.header.moduleNames[idx.toNat]!\n      if targets.contains m then\n        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}"\n')
compiled, actual = [], []
for line in run(probe).splitlines():
    if not line.startswith('DECL\t'): continue
    _, mod, n, internal, priv = line.split('\t')
    compiled.append(dict(module=mod, name=n, internal=internal, private=priv))
    if internal == priv == 'false': actual.append(n)
assert set(public) <= set(actual)
assert set(actual)==set(author['all_public_queries']) and len(actual)==2
extra = sorted(set(actual) - set(public))
queries = public + extra
save('compiled-declarations.json', compiled)
audit = EV / 'AxiomAudit.lean'
audit.write_text('import TorusNormalProfile\n' + ''.join('#print axioms ' + n + '\n' for n in queries))
axlog = run(audit)
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", axlog, re.M)
axioms = sorted({x.strip() for a in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', axlog) for x in a.split(',') if x.strip()})
after = hashes()
save('hashes-after.json', after)
save('fresh-object-hashes.json', {rel(p): sha(p) for p in sorted(OBJ.rglob('*')) if p.is_file()})
passed = (len(runs) == len(sources)+2 and all(r['exit_code'] == r['warnings'] == 0 for r in runs) and all(r['diagnostic_bytes'] == 0 for r in runs[:len(sources)]) and reported == queries and set(axioms) <= {'Classical.choice', 'Quot.sound', 'propext'} and before == after)
v = dict(source_count=len(sources), public_count=len(queries), source_scanned_public_count=len(public), private_helper_count=len(private), all_public_queries=queries, generated_public=extra, sources=freeze, runs=runs, axioms=axioms, actual_header_source_count=len(resolved), implicit_Init_included=True, accepted_A7_modules=accepted_a7, reused_old_module_count=len(cache), tracked_hash_count=len(before), hashes_unchanged=before == after, independent_review=True,actual_whole_closed_normal_profile_proved=True,standard_attaching_pair_proved=False,full_original_theorem_proved=False, toolchain=subprocess.check_output([str(TOOL), '--version'], text=True).strip(), recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
v['pass'] = passed
save('verification.json', v)
print('FINAL', passed, flush=True)
raise SystemExit(0 if passed else 1)
