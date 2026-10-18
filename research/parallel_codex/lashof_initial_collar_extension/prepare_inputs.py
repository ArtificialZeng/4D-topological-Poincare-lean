"""Bind accepted relative-support peer and actual selected source/cache families.
Only this author's new directory is writable; no old mathematical rebuild.
"""
from pathlib import Path
import hashlib, importlib.util, json, re, sys
sys.dont_write_bytecode = True
W = Path(__file__).resolve().parent
ROOT = W.parents[2]
PEER = ROOT/'research/parallel_codex/lashof_boundary_stationary_extension/independent-review'
read = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel = lambda p: str(Path(p).resolve().relative_to(ROOT))
absolute = lambda p: Path(p) if Path(p).is_absolute() else ROOT/p
save = lambda n,d: (W/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
controls = {}; frozen = {}; bank = {}; packs = []
def add(p,h):
    p = str(Path(p).resolve())
    assert p not in bank or bank[p] == h, ('accepted digest disagreement',p)
    bank[p] = h
def accept(peer):
    receipt = peer/'root-acceptance.json'
    rr = read(receipt); assert rr['status'] == 'ROOT_ACCEPTED'
    chosen = {}
    for key, names in [('verification_sha256',['verification.json','evidence/verification.json']),
                       ('report_sha256',['REPORT.md']),
                       ('final_freeze_sha256',['FINAL_REVIEW_FREEZE.json','FINAL_FREEZE.json'])]:
        found = [peer/n for n in names if (peer/n).is_file() and sha(peer/n) == rr[key]]
        assert len(found) == 1, ('receipt binding failed',str(peer),key)
        chosen[key] = found[0]
    for p in [receipt,*chosen.values()]: controls[rel(p)] = sha(p)
    final = read(chosen['final_freeze_sha256'])
    files = final.get('files',final.get('artifacts')); assert files
    for n,row in files.items():
        h = row['sha256'] if isinstance(row,dict) else row
        p = Path(n)
        if not p.is_absolute():
            p = ROOT/p if p.parts[0] in ['research','stable435','toolchains'] else peer/p
        assert p.is_file() and sha(p) == h, ('accepted frozen artifact drift',str(p))
        frozen[rel(p)] = h; add(p,h)
    for n,h in read(peer/'evidence/hashes-after.json').items(): add(absolute(n),h)
    for name in ['evidence/hashes-after.json','evidence/actual-loader.json',
                 'evidence/real-headers.json','INPUT_LOCK.json','SOURCE_FREEZE.json']:
        p = peer/name
        if p.is_file(): controls[rel(p)] = sha(p)
    packs.append(dict(peer=rel(peer),root_receipt_sha256=sha(receipt),
                      verification_sha256=rr['verification_sha256'],
                      final_freeze_sha256=rr['final_freeze_sha256'],
                      frozen_artifacts_checked=len(files)))
accept(PEER)
pv = read(PEER/'evidence/verification.json')
for p in pv['accepted_packs']: accept(ROOT/p['peer'])
priorlock = read(PEER/'INPUT_LOCK.json')
headers = read(PEER/'evidence/real-headers.json')
loader = read(PEER/'evidence/actual-loader.json')
assert set(headers) == set(loader)
priorowned = read(PEER/'SOURCE_FREEZE.json')['sources']
candidates = {}
for m,d in loader.items():
    s = absolute(headers[m]['source']).resolve()
    q = Path(d['resolved_path']).resolve()
    assert sha(s) == bank[str(s)] and sha(q) == d['sha256'] == bank[str(q)]
    if m in priorowned:
        assert sha(s) == priorowned[m]['sha256']
        family = {q,*q.parent.glob(q.name+'.*'),*q.parent.glob(q.stem+'.ir*'),*q.parent.glob(q.stem+'.ilean')}
        arts = {rel(p):bank[str(p.resolve())] for p in family if p.is_file()}
    else:
        a = priorlock['approved_modules'][m]
        assert a['source'] == rel(s) and a['source_sha256'] == sha(s)
        assert a['object'] == str(q) and a['object_sha256'] == d['sha256']
        arts = a['artifacts']
    candidates[m] = dict(source=rel(s),source_sha256=sha(s),object=str(q),
                         object_sha256=d['sha256'],artifacts=arts,
                         accepted_peer_matches=[dict(peer=rel(PEER),
                           accepted_loader=rel(PEER/'evidence/actual-loader.json'),
                           object=str(q),sha256=d['sha256'])])
freeze = read(W/'SOURCE_FREEZE.json'); sources = freeze['sources']
assert list(sources) == ['InitialTimeRescale','InitialCollarExtension']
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
    resolved[m] = p
    for dep in imports(p): resolve(dep)
for m in sources: resolve(m)
approved = {m:candidates[m] for m in resolved if m not in sources}
for m,a in approved.items():
    q = Path(a['object'])
    family = {q,*q.parent.glob(q.name+'.*'),*q.parent.glob(q.stem+'.ir*'),*q.parent.glob(q.stem+'.ilean')}
    family = {p.resolve() for p in family if p.is_file()}
    assert {rel(p) for p in family} == set(a['artifacts']), ('accepted family membership drift',m)
    for p in family: assert sha(p) == a['artifacts'][rel(p)], ('accepted family digest drift',m,str(p))
cfg = dict(tool=str(ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'),
           cwd=str(ROOT/'stable435/formal'),
           LEAN_PATH=':'.join(map(str,[PEER/'evidence/objects',PEER/'accepted-objects'])),
           scope='AUTHOR fresh2: retained T/Nb and constructed positive whole-I rescale. Exact ROOT_ACCEPTED old J2 peer and original source/cache families reused read-only.',
           author_verification=True,independent_verification=False,
           prior_authored_prerequisites=['UniformLocalTimeRelativeSupport','BoundaryStationaryLocalExtension'],
           no_author_current_target_fallback=True,old_closure_rebuilt=False,
           source_resolution='Own SOURCE_FREEZE and exact approved old source/module map; no fuzzy search.')
save('environment.json',cfg)
save('INPUT_LOCK.json',dict(status='EXACT_ROOT_ACCEPTED_RELATIVE_SUPPORT_AND_CACHE_FAMILIES_LOCKED',
      accepted_packs=packs,control_files=controls,frozen_artifacts=frozen,approved_modules=approved,
      current_target_development_objects_approved=False,old_closure_rebuilt=False,
      native_companions_rehashed_against_accepted_manifests=True,
      prior_peer_rehashed_all_native_companions=False,prior_authorship_disclosed=True))
print('LOCKED',len(approved),'actual reused modules;',len(frozen),'accepted frozen artifacts',flush=True)
