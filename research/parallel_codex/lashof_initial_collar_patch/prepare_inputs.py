"""Lock the exact accepted J/q/regular-operation source and cache union.
No earlier proof, cache, receipt or configuration is modified or rebuilt.
"""
from pathlib import Path
import hashlib, importlib.util, json, re, sys
sys.dont_write_bytecode = True
W = Path(__file__).resolve().parent; ROOT = W.parents[2]
read = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel = lambda p: str(Path(p).resolve().relative_to(ROOT))
absolute = lambda p: Path(p) if Path(p).is_absolute() else ROOT/p
save = lambda n,d: (W/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
PACKS = [ROOT/'research/parallel_codex/lashof_initial_collar_extension/independent-review',
         ROOT/'research/parallel_codex/lashof_vertical_coordinates/independent-review',
         ROOT/'research/terminal_codex_wave_20261018/periodic_lift/resume-016']
controls = {}; frozen = {}; packs = []; candidates = {}
for peer in PACKS:
    rr = read(peer/'root-acceptance.json'); assert rr['status'] == 'ROOT_ACCEPTED'
    chosen = {}
    for key,names in [('verification_sha256',['verification.json','evidence/verification.json']),
                      ('report_sha256',['REPORT.md']),
                      ('final_freeze_sha256',['FINAL_REVIEW_FREEZE.json','FINAL_FREEZE.json'])]:
        found = [peer/n for n in names if (peer/n).is_file() and sha(peer/n) == rr[key]]
        assert len(found) == 1, ('exact receipt binding',str(peer),key)
        chosen[key] = found[0]
    for p in [peer/'root-acceptance.json',*chosen.values()]: controls[rel(p)] = sha(p)
    final = read(chosen['final_freeze_sha256']); files = final.get('files',final.get('artifacts'))
    assert files
    bank = {}
    def add(p,h):
        key = str(Path(p).resolve())
        assert key not in bank or bank[key] == h, ('conflicting peer digest',str(peer),key)
        bank[key] = h
    for n,row in files.items():
        h = row['sha256'] if isinstance(row,dict) else row
        p = Path(n)
        if not p.is_absolute():
            p = ROOT/p if p.parts[0] in ['research','stable435','toolchains'] else peer/p
        assert p.is_file() and sha(p) == h, ('accepted frozen artifact drift',str(p))
        frozen[rel(p)] = h; add(p,h)
    af = peer/'evidence/hashes-after.json'
    for n,h in read(af).items(): add(absolute(n),h)
    # The J peer deliberately rechecked only old main objects/research companions.
    # Its locked per-module maps retain the accepted full native-family digests.
    lockpath = peer/'INPUT_LOCK.json'
    if lockpath.is_file():
        for a in read(lockpath).get('approved_modules',{}).values():
            for n,h in a.get('artifacts',a.get('accepted_artifacts',{})).items(): add(absolute(n),h)
        controls[rel(lockpath)] = sha(lockpath)
    hf = next(peer/'evidence'/n for n in ['real-headers.json','headers.json']
              if (peer/'evidence'/n).is_file())
    lf = peer/'evidence/actual-loader.json'
    headers = read(hf); loader = read(lf); assert set(headers) == set(loader)
    for p in [hf,lf,af]: controls[rel(p)] = sha(p)
    for m,d in loader.items():
        raw = headers[m]
        s = absolute(raw['source'] if isinstance(raw,dict) else raw).resolve()
        q = Path(d.get('resolved_path',d.get('physical_object',d['selected_path']))).resolve()
        assert str(s) in bank and str(q) in bank, ('source/main absent accepted bank',m,str(peer))
        assert bank[str(q)] == d['sha256'], ('accepted main binding mismatch',m)
        family = {q,*q.parent.glob(q.name+'.*'),*q.parent.glob(q.stem+'.ir*'),*q.parent.glob(q.stem+'.ilean')}
        family = {p.resolve() for p in family if p.is_file()}
        assert all(str(p) in bank for p in family), ('unbound current companion',m)
        row = dict(source=rel(s),source_sha256=bank[str(s)],object=str(q),object_sha256=d['sha256'],
                   artifacts={rel(p):bank[str(p)] for p in family},
                   accepted_peer_matches=[dict(peer=rel(peer),accepted_headers=rel(hf),
                       accepted_loader=rel(lf),object=str(q),sha256=d['sha256'])])
        if m in candidates:
            a = candidates[m]
            assert a['source'] == row['source'] and a['source_sha256'] == row['source_sha256'], \
                ('conflicting accepted module source',m)
            a['accepted_alternatives'].append(row)
        else:
            row['accepted_alternatives'] = []; candidates[m] = row
    packs.append(dict(peer=rel(peer),root_receipt_sha256=sha(peer/'root-acceptance.json'),
                      verification_sha256=rr['verification_sha256'],
                      final_freeze_sha256=rr['final_freeze_sha256'],
                      frozen_artifacts_checked=len(files),loaded_modules=len(loader)))
freeze = read(W/'SOURCE_FREEZE.json'); sources = freeze['sources']
assert list(sources) == ['SampleCollarRegions','InitialCollarPatch']
spec = importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec); spec.loader.exec_module(parser)
def imports(p):
    out = []; prelude = False
    for line in parser.without_comments(p.read_text()).splitlines():
        line = line.strip()
        if not line or line == 'module': continue
        if line == 'prelude': prelude = True; continue
        match = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
        if not match: break
        out.extend(match[1].split())
    if not prelude and 'Init' not in out: out.insert(0,'Init')
    return out
resolved = {}
def resolve(m):
    if m in resolved: return
    if m in sources:
        p = ROOT/sources[m]['source']; assert sha(p) == sources[m]['sha256']
    else:
        assert m in candidates, ('missing accepted prerequisite',m)
        p = ROOT/candidates[m]['source']
        assert sha(p) == candidates[m]['source_sha256'], ('accepted source drift',m)
    resolved[m] = p
    for dep in imports(p): resolve(dep)
for m in sources: resolve(m)
approved = {m:candidates[m] for m in resolved if m not in sources}
overlay = W/'accepted-objects'; overlay.mkdir(exist_ok=False); links = {}
for m,a in approved.items():
    q = Path(a['object']); assert sha(q) == a['object_sha256'], ('accepted main drift',m)
    target = overlay.joinpath(*m.split('.')).with_suffix('.olean')
    target.parent.mkdir(parents=True,exist_ok=True)
    for n,h in a['artifacts'].items():
        p = ROOT/n; assert sha(p) == h, ('accepted companion drift',m,n)
        dest = target.with_name(target.stem+p.name[len(q.stem):])
        assert not dest.exists()
        dest.symlink_to(p.resolve())
        links[str(dest.relative_to(ROOT))] = dict(module=m,physical_path=str(p.resolve()),sha256=h)
for m in sources: assert not (overlay/(m+'.olean')).exists()
save('accepted-overlay.json',links)
save('environment.json',dict(tool=str(ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'),
    cwd=str(ROOT/'stable435/formal'),LEAN_PATH=str(overlay),
    scope='AUTHOR fresh2 actual initial collar patch F and endpoint H/newh. Only exact ROOT_ACCEPTED J/q/RegularFamilyOperations proof objects are available as older prerequisites.',
    author_verification=True,independent_verification=False,old_closure_rebuilt=False,
    no_author_current_target_fallback=True,
    prior_authored_prerequisites=['InitialTimeRescale','InitialCollarExtension','UniformLocalTimeRelativeSupport'],
    source_resolution='Own SOURCE_FREEZE and selected exact accepted module/source/object map; no fuzzy search.'))
save('INPUT_LOCK.json',dict(status='THREE_EXACT_ROOT_ACCEPTED_PEERS_LOCKED',accepted_packs=packs,
    control_files=controls,frozen_artifacts=frozen,approved_modules=approved,
    old_closure_rebuilt=False,current_target_development_objects_approved=False,
    native_companions_rehashed_against_accepted_manifests=True,prior_authorship_disclosed=True))
print('LOCKED',len(approved),'reused modules;',len(links),'readonly cache links;',
      len(frozen),'accepted frozen artifacts',flush=True)
