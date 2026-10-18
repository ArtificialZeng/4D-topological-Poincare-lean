"""Lock exact ROOT_ACCEPTED cubical proof objects and accepted cache families.
No old source/cache write and no old mathematical rebuild or re-review.
"""
from pathlib import Path
import hashlib,json,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
ROOT=W.parents[2]
PEER=ROOT/'research/parallel_codex/lashof_cube_extension/independent-review'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
rel=lambda p:str(Path(p).relative_to(ROOT))
absolute=lambda p:Path(p)if Path(p).is_absolute()else ROOT/p
bank={};controls={};frozen={};packs=[]
def add(p,h):
    k=str(p.resolve())
    assert k not in bank or bank[k]==h,('accepted digest disagreement',k)
    bank[k]=h
def manifest_path(peer,n):
    p=Path(n)
    if p.is_absolute():return p
    return ROOT/p if(ROOT/p).is_file()else peer/p
def accept(peer):
    rr=read(peer/'root-acceptance.json');assert rr['status']=='ROOT_ACCEPTED'
    controls[rel(peer/'root-acceptance.json')]=sha(peer/'root-acceptance.json')
    chosen={}
    for k,opts in [('verification_sha256',['verification.json','evidence/verification.json']),
                   ('report_sha256',['REPORT.md']),
                   ('final_freeze_sha256',['FINAL_REVIEW_FREEZE.json','FINAL_FREEZE.json'])]:
        pp=[peer/n for n in opts if(peer/n).is_file()and sha(peer/n)==rr[k]]
        assert len(pp)==1,(peer,k)
        p=pp[0];controls[rel(p)]=sha(p);chosen[k]=p
    ff=read(chosen['final_freeze_sha256'])
    rows=ff.get('files',ff.get('artifacts'))
    assert rows
    for n,r in rows.items():
        h=r['sha256']if isinstance(r,dict)else r
        p=manifest_path(peer,n);assert sha(p)==h,('accepted freeze drift',p)
        frozen[rel(p)]=h;add(p,h)
    hashes=read(peer/'evidence/hashes-after.json')
    for n,h in hashes.items():add(absolute(n),h)
    for name in ['evidence/hashes-after.json','evidence/actual-loader.json','evidence/real-headers.json']:
        p=peer/name
        if p.is_file():controls[rel(p)]=sha(p)
    packs.append(dict(peer=rel(peer),root_receipt_sha256=sha(peer/'root-acceptance.json'),
                      verification_sha256=rr['verification_sha256'],
                      final_freeze_sha256=rr['final_freeze_sha256'],
                      frozen_artifacts_checked=len(rows)))
    return rr
rr=accept(PEER)
pv=read(PEER/'evidence/verification.json')
for p in pv['accepted_packs']:accept(ROOT/p['peer'])
heads=read(PEER/'evidence/real-headers.json')
loader=read(PEER/'evidence/actual-loader.json')
approved={}
for m,d in loader.items():
    r=heads[m];s=absolute(r['source']if isinstance(r,dict)else r).resolve()
    q=Path(d.get('resolved_path',d.get('physical_object',d.get('physical_path',d['selected_path'])))).resolve()
    h=d.get('sha256',d.get('object_sha256'))
    assert sha(s)==bank[str(s)],('unaccepted source',m)
    assert sha(q)==h==bank[str(q)],('unaccepted main object',m)
    family={q,*q.parent.glob(q.name+'.*'),*q.parent.glob(q.stem+'.ir*'),*q.parent.glob(q.stem+'.ilean')}
    family={p.resolve()for p in family if p.is_file()}
    for p in family:assert str(p)in bank and sha(p)==bank[str(p)],('unaccepted companion',m,str(p))
    approved[m]=dict(source=rel(s),source_sha256=bank[str(s)],object=str(q),object_sha256=h,
                     artifacts={rel(p):bank[str(p)]for p in sorted(family)},
                     accepted_peer_matches=[dict(peer=rel(PEER),object=str(q),sha256=h)])
cfg=read(PEER/'evidence/environment.json')
paths=list(map(Path,cfg['LEAN_PATH'].split(':')))
assert len(paths)==len(set(paths))and all(p.is_dir()for p in paths)
cfg['scope']='AUTHOR fresh2: relative support and actual boundary-stationary consumer. ROOT_ACCEPTED cubical peer5 and exact accepted cache families reused read-only; no development target fallback.'
cfg['author_verification']=True;cfg['independent_verification']=False
cfg['source_resolution']='Own SOURCE_FREEZE plus INPUT_LOCK approved exact module sources; no fuzzy search.'
(W/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
lock=dict(status='ROOT_ACCEPTED_CUBICAL_PEER_AND_FULL_CACHE_FAMILIES_LOCKED',accepted_packs=packs,
          control_files=controls,frozen_artifacts=frozen,approved_modules=approved,
          current_target_development_objects_approved=False,old_closure_rebuilt=False,
          native_companions_rehashed_against_accepted_manifests=True,
          root5_original_gate_rehashed_all_native_companions=False)
(W/'INPUT_LOCK.json').write_text(json.dumps(lock,indent=2)+'\n')
print(json.dumps(dict(pass_=True,accepted_packs=packs,available_modules=len(approved),
                     frozen_artifacts_checked=len(frozen),input_lock_sha256=sha(W/'INPUT_LOCK.json')),
                 indent=2),flush=True)
