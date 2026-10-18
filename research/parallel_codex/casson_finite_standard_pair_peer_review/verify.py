"""Independent finite-pair acceptance. All writes are inside this peer directory.
Read author and prior independent verifiers as indices; independently resolve
complete headers, enforce exact accepted closures, build all four original
complete files, enumerate compiled ownership, and audit every public constant.
No author finite-pair object is an input. Run: python3 -B verify.py
"""
from pathlib import Path
import collections, datetime, hashlib, json, os, re, subprocess, sys, time
sys.dont_write_bytecode = True
REVIEW = Path(__file__).resolve().parent
ROOT = REVIEW.parents[2]
W = REVIEW.with_name('casson_finite_standard_pair')
EV = REVIEW / 'evidence-independent-fresh4-r3'
assert not EV.exists(), 'Preserve attempts; choose another evidence directory'
EV.mkdir(); OBJ = EV / 'objects'; OBJ.mkdir()
OWN = ['FinitePairFromSphere', 'ActualFiniteStandardPair', 'StandardNormalComparison', 'ActualFiniteMarkedPair']
TOOL = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def sha(p):
    h = hashlib.sha256()
    with p.open('rb') as f:
        for block in iter(lambda: f.read(1048576), b''): h.update(block)
    return h.hexdigest()
def rel(p): return str(p.relative_to(ROOT))
def save(n, x): (EV / n).write_text(json.dumps(x, indent=2, ensure_ascii=False) + '\n')
def read(p): return json.loads(p.read_text())

# Standalone nested-comment parser, inspected against the reference parser.
def clean(source):
    out = []; i = depth = 0; string = False
    while i < len(source):
        if depth:
            if source.startswith('/-', i): depth += 1; i += 2
            elif source.startswith('-/', i): depth -= 1; i += 2
            else:
                if source[i] == '\n': out.append('\n')
                i += 1
        elif string:
            out.append(source[i])
            if source[i] == '\\' and i + 1 < len(source):
                out.append(source[i + 1]); i += 2; continue
            if source[i] == '"': string = False
            i += 1
        elif source.startswith('/-', i): depth = 1; i += 2
        elif source.startswith('--', i):
            end = source.find('\n', i); i = len(source) if end == -1 else end
        else:
            if source[i] == '"': string = True
            out.append(source[i]); i += 1
    assert depth == 0
    return ''.join(out)

def imports(p):
    result = []; prelude = False
    for line in clean(p.read_text()).splitlines():
        line = line.strip()
        if not line or line == 'module': continue
        if line == 'prelude': prelude = True; continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not m: break
        result += m[1].split()
    if not prelude and 'Init' not in result: result.insert(0, 'Init')
    return result

cfg = read(W / 'environment.json')
assert Path(cfg['tool']) == TOOL
search = list(map(Path, cfg['source_search_paths']))
resolved = {}; edges = {}; order = []
def resolve(n):
    if n in resolved: return
    f = Path(*n.split('.')).with_suffix('.lean')
    candidates = [d / f for d in search if (d / f).is_file()]
    assert candidates, ('unresolved header', n)
    s = candidates[0].resolve(); resolved[n] = s; edges[n] = imports(s)
    for dep in edges[n]: resolve(dep)
    order.append(n)
resolve(OWN[-1])
assert set(OWN) <= set(resolved) and 'Init' in resolved
fresh_order = [n for n in order if n in OWN]
freeze = read(W / 'source-freeze.json')
assert freeze['sources'] == {rel(resolved[n]): sha(resolved[n]) for n in OWN}
assert freeze['compatibility_ports'] == freeze['profile_dependency'] == {}
author = read(W / 'evidence/verification.json')
assert author['pass'] and author['sources'] == freeze['sources']
# Frozen copies are retained for evidence, but compilation uses actual originals.
for n in OWN:
    d = EV / 'frozen-sources' / (n + '.lean'); d.parent.mkdir(exist_ok=True)
    d.write_bytes(resolved[n].read_bytes())
save('source-freeze.json', freeze)

T = REVIEW.with_name('casson_torus_pair_peer_review') / 'evidence-independent-fresh9-r4'
S = REVIEW.with_name('casson_standard_handle_peer_review') / 'evidence'
tracked = set(resolved.values())
closures = []
for d in [T, S]:
    v = read(d / 'verification.json')
    assert v['pass'] and v['independent_review'] and v['hashes_unchanged']
    h = read(d / 'hashes-after.json'); b = read(d / 'hashes-before.json'); assert h == b
    fh = read(d / 'fresh-object-hashes.json')
    headers = read(d / 'resolved-real-headers.json')
    cache = read(d / 'cache-reuse.json')
    overlay = read(d / 'overlay-map.json') if (d / 'overlay-map.json').exists() else None
    for category in ['sources', 'compatibility_ports', 'profile_dependency']:
        for p, digest in v.get(category, {}).items(): assert sha(ROOT / p) == digest
    # Require the same official executable as both accepted independent reviews.
    assert h[rel(TOOL)] == sha(TOOL)
    for file in ['verification.json', 'hashes-before.json', 'hashes-after.json', 'fresh-object-hashes.json',
                 'resolved-real-headers.json', 'cache-reuse.json', 'environment.json', 'runs.json',
                 'compiled-declarations.json', 'AxiomAudit.log']:
        tracked.add(d / file)
    if overlay is not None: tracked.add(d / 'overlay-map.json')
    for name in ['public-census.json', 'declarations.json', 'source-inventory.json']:
        if (d/name).is_file(): tracked.add(d/name)
    for file in ['source-freeze.json', 'verify-successful.py', 'reference-cache-scope.json']:
        if (d / file).exists(): tracked.add(d / file)
    tracked.add(d.parent / 'REPORT.md')
    closures.append((d, v, h, fh, headers, cache, overlay))
# The accepted torus freeze is the actual author's frozen nine-file bundle.
torusfreeze = REVIEW.with_name('casson_torus_pair') / 'source-freeze.json'
tf = read(torusfreeze)
assert all(tf[k] == closures[0][1][k] for k in ['sources','compatibility_ports','profile_dependency'])
tracked.add(torusfreeze)

pattern = re.compile(r'^(?P<private>private\s+)?(?:(?:noncomputable|public|protected)\s+)*(?P<kind>def|abbrev|theorem|lemma|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)', re.M)
source_census = {}
for n in OWN:
    body = clean(resolved[n].read_text())
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b', body), n
    source_census[n] = [dict(name=m['name'], kind=m['kind'], private=bool(m['private'])) for m in pattern.finditer(body)]
assert [len(source_census[n]) for n in OWN] == [5,1,8,4]
# Namespace-ending generated declaration is still audited below; no private helper.
assert not any(d['private'] for ds in source_census.values() for d in ds)
save('source-census.json', source_census)

cache = {}; overlaymap = {}; closure_matches = collections.Counter()
for n, s in sorted(resolved.items()):
    if n in OWN: continue
    f = Path(*n.split('.')).with_suffix('.olean')
    selected = next((c for c in closures if (c[0] / 'objects' / f).is_file()), None)
    assert selected is not None, ('outside accepted closures', n)
    d,v,h,fh,headers,oldcache,oldoverlay = selected
    p = d / 'objects' / f; target = p.resolve()
    assert headers[n] == rel(s) and h[rel(s)] == sha(s), ('accepted source mismatch', n)
    artifacts = sorted(set([target] + list(target.parent.glob(target.name + '.*')) + list(target.parent.glob(target.stem + '.ir*'))))
    if n in oldcache:
        old = oldcache[n]
        assert old['source'] == rel(s) and old['source_sha256'] == sha(s)
        assert old['sha256'] == sha(target)
        oldselected = ROOT / old['selected_path']
        assert oldselected.resolve() == target
        assert set(old['artifacts']) == {rel(a) for a in artifacts}, ('sidecar set changed', n)
        originmode = old.get('mode',old.get('accepted_history'))
    else:
        assert v['sources'].get(rel(s), v.get('compatibility_ports',{}).get(rel(s), v.get('profile_dependency',{}).get(rel(s)))) == sha(s)
        originmode = 'independently-built-complete-frozen-source'
    for a in artifacts:
        assert fh.get(rel(a), h.get(rel(a))) == sha(a), ('accepted artifact changed', n, a)
        oldentry = p.parent / a.name
        assert oldentry.is_file() and oldentry.resolve() == a
        if oldoverlay is not None:
            if oldentry.is_symlink(): assert oldoverlay[rel(oldentry)] == rel(a)
            else: assert rel(a) in fh
        q = OBJ / f.parent / a.name; q.parent.mkdir(parents=True, exist_ok=True)
        assert not q.exists(); q.symlink_to(a)
        overlaymap[rel(q)] = rel(a); tracked.add(a)
    assert not target.is_relative_to(W), ('author target object selected', n)
    kind = 'accepted-torus-r4-closure' if d == T else 'accepted-standard-handle-closure'
    closure_matches[kind] += 1
    cache[n] = dict(source=rel(s), source_sha256=sha(s), selected_path=rel(p), resolved_path=rel(target),
                    sha256=sha(target), artifacts={rel(a):sha(a) for a in artifacts}, mode=kind,
                    prior_mode=originmode, acceptance=rel(d/'verification.json'))
save('cache-reuse.json', cache); save('overlay-map-before.json', overlaymap)
save('resolved-real-headers.json', {n:rel(p) for n,p in resolved.items()})
save('import-edges.json', edges)
save('accepted-closures.json', dict(torus=rel(T/'verification.json'), standard=rel(S/'verification.json'),
    module_counts=dict(closure_matches), all_other_reference_rebuilds=0,
    prior_torus_mode_counts=collections.Counter(c['prior_mode'] for c in cache.values() if c['mode']=='accepted-torus-r4-closure')))

env = os.environ.copy()
for k in ['LEAN_SYSROOT','LEAN_SRC_PATH','LEAN_PATH']: env.pop(k, None)
env['LEAN_PATH'] = str(OBJ)
env['PATH'] = str(TOOL.parent) + os.pathsep + env['PATH']
save('environment.json', dict(LEAN_PATH=env['LEAN_PATH'], tool=str(TOOL), cwd=cfg['cwd'],
    source_search_paths=list(map(str,search)), fresh_order=fresh_order,
    only_explicit_loader_root=str(OBJ), selected_cache_roots=[str(T/'objects'),str(S/'objects')],
    excluded_from_every_cache=OWN, author_finite_pair_objects_loaded=False,
    removed_environment_overrides=['LEAN_SYSROOT','LEAN_SRC_PATH'], new_source_fallbacks=[]))
assert all(not (OBJ / (n+'.olean')).exists() for n in OWN)
for d in [ROOT/'stable435/formal', ROOT/'stable435/differential-geometry'] + [p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
    for name in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
        if (d/name).is_file(): tracked.add((d/name).resolve())
for name in ['REPORT.md','HANDOFF.md','environment.json','verify.py','source-freeze.json','evidence/verification.json']:
    tracked.add(W/name)
tracked.update([Path(__file__).resolve(), TOOL, REVIEW/'EndpointContract.lean'])
# All fixed evidence/inputs exist before the first build, including audit code.
inventory = EV / 'DeclarationInventory.lean'
inventory.write_text('import '+OWN[-1]+'''\nopen Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`FinitePairFromSphere, `ActualFiniteStandardPair, `StandardNormalComparison, `ActualFiniteMarkedPair]
  liftIO do
    let sp ← searchPathRef.get
    IO.println s!"SEARCHPATH\\t{sp}"
    for m in env.header.moduleNames do
      IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}"
''')
# Audit exact expected source names plus the compiled census supplement below.
expected_names = ['Poincare4D.CassonFiniteStandardPair.'+d['name'] for n in OWN for d in source_census[n]]
audit = EV / 'AxiomAudit.lean'
audit.write_text('import '+OWN[-1]+'\n'+''.join('#print axioms '+n+'\n' for n in expected_names))
contract = EV/'EndpointContract.lean'; contract.write_bytes((REVIEW/'EndpointContract.lean').read_bytes())
elaborated = EV/'ElaboratedInputs.lean'; elaborated.write_bytes((REVIEW/'ElaboratedInputs.lean').read_bytes())
tracked.add(REVIEW/'ElaboratedInputs.lean')
(EV/'verify-successful.py').write_bytes(Path(__file__).read_bytes())
version = subprocess.check_output([str(TOOL),'--version'], text=True).strip()
(EV/'toolchain-version.log').write_text(version+'\n')
assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
for p in EV.rglob('*'):
    if p.is_file() and not p.is_symlink(): tracked.add(p)
def hashes(): return {rel(p):sha(p) for p in sorted(tracked)}
before = hashes(); save('hashes-before.json', before)
runs=[]
def run(stage, p, module=None):
    root = p.parents[len(module.split('.'))-1] if module else p.parent
    cmd = [str(TOOL),'-DmaxHeartbeats=8000000','--root='+str(root),str(p)]
    out = OBJ/Path(*module.split('.')).with_suffix('.olean') if module else None
    if out:
        assert not out.exists(); out.parent.mkdir(parents=True,exist_ok=True); cmd += ['-o',str(out)]
    input_before=sha(p)
    start=time.monotonic(); q=subprocess.run(cmd,cwd=cfg['cwd'],env=env,capture_output=True,text=True)
    log=q.stdout+q.stderr; (EV/(stage+'.log')).write_text(log)
    runs.append(dict(stage=stage,module=module,command=cmd,output=rel(out) if out else None,
        exit_code=q.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),seconds=round(time.monotonic()-start,3),
        input_sha256_before=input_before,input_sha256_after=sha(p)))
    save('runs.json',runs); print(stage,q.returncode,len(log.encode()),flush=True)
    if q.returncode:
        print(log,flush=True); save('failure.json',dict(stage=stage,runs=runs)); raise SystemExit(q.returncode)
    return log
print('INDEPENDENT FRESH4',len(resolved),'headers',len(before),'hashes',dict(closure_matches),flush=True)
for n in fresh_order: run(n,resolved[n],n)
compiled=[]; census={n:[] for n in OWN}; loaded={}
for line in run('DeclarationInventory',inventory).splitlines():
    if line.startswith('DECL\t'):
        _,m,n,i,p=line.split('\t'); compiled.append(dict(module=m,name=n,internal=i,private=p))
        if i==p=='false': census[m].append(n)
    elif line.startswith('LOAD\t'):
        _,m,p=line.split('\t'); loaded[m]=p
queries=[q for n in OWN for q in census[n]]
assert len(queries)==len(set(queries))
assert set(expected_names) <= set(queries)
assert len(queries)==19 and [len(census[n]) for n in OWN]==[5,2,8,4]
save('compiled-declarations.json',compiled); save('public-census.json',census)
assert set(loaded)==set(resolved), ('actual loader/header mismatch',set(loaded)^set(resolved))
assert all(Path(p)==OBJ/Path(*m.split('.')).with_suffix('.olean') for m,p in loaded.items())
save('actual-loader-paths.json',loaded)
# The source scan's 18 names omit one generated public declaration. Audit the
# actual entire compiled public inventory, retaining the initial audit input.
extra=[q for q in queries if q not in expected_names]
fullaudit=EV/'CompiledAxiomAudit.lean'
fullaudit.write_text('import '+OWN[-1]+'\n'+''.join('#print axioms '+n+'\n' for n in queries))
log=run('AxiomAudit',fullaudit)
rows=re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log,re.M)
bydecl={n:sorted(x.strip() for x in a.split(',') if x.strip()) for n,a in rows}
assert [n for n,a in rows]==queries
assert all(set(a)<=ALLOWED for a in bydecl.values())
save('axioms-by-declaration.json',bydecl); save('generated-public.json',extra)
run('EndpointContract',contract)
run('ElaboratedInputs',elaborated)
after=hashes();save('hashes-after.json',after)
freshhash={rel(p):sha(p) for p in sorted(OBJ.rglob('*')) if p.is_file() and not p.is_symlink()}
save('fresh-object-hashes.json',freshhash)
overlayafter={rel(p):rel(p.resolve()) for p in sorted(OBJ.rglob('*')) if p.is_symlink()}
save('overlay-map-after.json',overlayafter)
passed=(len(runs)==8 and all(r['exit_code']==r['warnings']==0 and r['input_sha256_before']==r['input_sha256_after'] for r in runs)
    and all(r['diagnostic_bytes']==0 for r in runs[:4]) and before==after and overlaymap==overlayafter)
v=dict(sources=freeze['sources'],compatibility_ports={},profile_dependency={},fresh_source_count=4,
    own_source_count=4,own_public_count=len(queries),all_public_count=len(queries),
    public_counts={n:len(c) for n,c in census.items()},compiled_declaration_count=len(compiled),
    source_private_helper_counts={n:sum(d['private'] for d in ds) for n,ds in source_census.items()},
    generated_public=extra,runs=runs,axioms=sorted({a for aa in bydecl.values() for a in aa}),
    all_public_queries=queries,actual_header_source_count=len(resolved),actual_loaded_module_count=len(loaded),
    implicit_Init_included=True,tracked_hash_count=len(before),hashes_unchanged=before==after,
    loader_overlay_unchanged=overlaymap==overlayafter,loader_sidecar_link_count=len(overlaymap),
    independent_review=True,author_finite_pair_objects_loaded=False,
    accepted_closures=[rel(T/'verification.json'),rel(S/'verification.json')],cache_mode_counts=dict(closure_matches),
    reference_prerequisites_freshly_rebuilt=0,sign_only_endpoint_checked=True,original_quotient_and_marking_checked=True,
    full_closed_normal_disk_and_rim_included=True,standard_normal_homeomorphism_full_unit_disk_surjective=True,
    actual_finite_setwise_pair_proved=passed,actual_finite_parameter_preserving_pair_proved=passed,
    older_raw_parent_tubes_identified=False,arbitrary_finite_parents_proved=False,infinite_Casson_handles_proved=False,
    full_original_theorem_proved=False,toolchain=version,
    scope='independent four complete frozen source builds; accepted independent torus r4 closure and StandardMarkedBall closure reused exactly',
    recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
v['pass']=passed; save('verification.json',v)
print('FINAL INDEPENDENT',passed,flush=True)
raise SystemExit(0 if passed else 1)
