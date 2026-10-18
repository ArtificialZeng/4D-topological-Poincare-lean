"""Reuse the exact ROOT_ACCEPTED old J2 prefixes, with no old-library rebuild."""
from pathlib import Path
import hashlib,importlib.util,json,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;ROOT=W.parents[3];A=W.parent
PEER=ROOT/'research/parallel_codex/lashof_boundary_stationary_extension/independent-review'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
rel=lambda p:str(Path(p).absolute().relative_to(ROOT))
absolute=lambda p:Path(p)if Path(p).is_absolute()else ROOT/p
save=lambda n,d:(W/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
lock=read(W/'AUTHOR_INPUT_LOCK.json');assert lock['status']=='AUTHOR_FINAL_FROZEN_AND_CHECKED'
controls={rel(Path(n)):h for n,h in lock['files'].items()}
for n,h in controls.items():assert sha(ROOT/n)==h
receipt=PEER/'root-acceptance.json';rr=read(receipt);assert rr['status']=='ROOT_ACCEPTED'
for name,key in [('verification.json','verification_sha256'),('REPORT.md','report_sha256'),('FINAL_REVIEW_FREEZE.json','final_freeze_sha256')]:
 p=PEER/name;assert sha(p)==rr[key];controls[rel(p)]=sha(p)
controls[rel(receipt)]=sha(receipt)
ff=read(PEER/'FINAL_REVIEW_FREEZE.json');frozen={}
for name,h in ff['files'].items():
 p=PEER/name;assert sha(p)==h;frozen[rel(p)]=h
heads=read(PEER/'evidence/real-headers.json');loaded=read(PEER/'evidence/actual-loader.json')
hashes={str(absolute(p).resolve()):h for p,h in read(PEER/'evidence/hashes-after.json').items()}
companions={}
for m,d in read(PEER/'evidence/accepted-prerequisite-match.json').items():
 companions[m]=d.get('accepted_artifacts',d.get('artifacts',{}))
for name in ['evidence/real-headers.json','evidence/actual-loader.json','evidence/hashes-after.json','evidence/accepted-prerequisite-match.json','evidence/environment.json']:
 p=PEER/name;controls[rel(p)]=sha(p)
sourcefreeze=read(A/'SOURCE_FREEZE.json');sources=sourcefreeze['sources'];mods=list(sources)
assert mods==['InitialTimeRescale','InitialCollarExtension']
for m,d in sources.items():assert sha(ROOT/d['source'])==d['sha256']
assert read(W/'REVIEW_INPUTS.json')['sources']==sources
spec=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
def imports(p):
 out=[];prelude=False
 for line in parser.without_comments(p.read_text()).splitlines():
  line=line.strip()
  if not line or line=='module':continue
  if line=='prelude':prelude=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  out.extend(m[1].split())
 if not prelude and'Init'not in out:out.insert(0,'Init')
 return out
resolved={}
def resolve(m):
 if m in resolved:return
 p=ROOT/sources[m]['source']if m in sources else absolute(heads[m]['source'])
 assert p.is_file();resolved[m]=p.resolve()
 for n in imports(p):resolve(n)
for m in mods:resolve(m)
cfg=read(PEER/'evidence/environment.json');paths=list(map(Path,cfg['LEAN_PATH'].split(':')))
assert len(paths)==2 and paths[0]==PEER/'evidence/objects'and paths[1]==PEER/'accepted-objects'
approved={};destinations={}
for m,s in resolved.items():
 if m in mods:continue
 d=loaded[m];o=Path(d['resolved_path']).resolve()
 assert sha(s)==hashes[str(s)]and sha(o)==d['sha256'],('accepted source/main drift',m)
 chosen=next(p.joinpath(*m.split('.')).with_suffix('.olean')for p in paths if p.joinpath(*m.split('.')).with_suffix('.olean').is_file())
 assert chosen.resolve()==o
 arts=companions.get(m,{rel(o):d['sha256']})
 if '/research/'in str(o):
  for n,h in arts.items():assert sha(ROOT/n)==h
 approved[m]=dict(source=rel(s),source_sha256=hashes[str(s)],object=str(o),object_sha256=d['sha256'],artifacts=arts,accepted_peer=rel(PEER))
 destinations[rel(chosen)]=dict(physical_path=str(o),accepted_sha256=d['sha256'],module=m,cache_reused_in_place=True)
for m in mods:assert all(not p.joinpath(*m.split('.')).with_suffix('.olean').exists()for p in paths)
for p in [W/'AUTHOR_INPUT_LOCK.json',W/'REVIEW_INPUTS.json',W/'SEMANTIC_REVIEW.md',Path(__file__),A/'SOURCE_FREEZE.json',A/'TARGET_AND_PRODUCERS.md',A/'PROOF_NOTES.md',A/'PROVENANCE.json']:
 controls[rel(p)]=sha(p)
save('SOURCE_FREEZE.json',dict(source_order=mods,sources=sources,author_freeze_sha256=sha(A/'SOURCE_FREEZE.json'),mathematical_author='proper_joint_review',reviewer_authored_targets=[]))
save('INPUT_LOCK.json',dict(status='EXACT_ROOT_ACCEPTED_PREREQUISITES_LOCKED',accepted_packs=[dict(peer=rel(PEER),root_receipt_sha256=sha(receipt),verification_sha256=rr['verification_sha256'],final_freeze_sha256=rr['final_freeze_sha256'],frozen_artifacts_checked=len(ff['files']))],control_files=controls,frozen_artifacts=frozen,approved_modules=approved,old_closure_rebuilt=False,old_prefixes_reused_without_copy_or_new_links=True))
save('accepted-overlay.json',destinations)
save('environment.json',dict(tool=cfg['tool'],cwd=cfg['cwd'],LEAN_PATH=':'.join(map(str,paths)),scope='Independent fresh2 initial collar retained-witness consumer; exact ROOT_ACCEPTED old J2 prefixes reused in place; no old proof rebuild or author target fallback.',reviewer_authored_targets=[],prior_authorship_disclosed=True,no_author_current_target_fallback=True,old_closure_rebuilt=False))
print('LOCKED',len(approved),'old modules',len(frozen),'peer frozen artifacts; no new old-library overlay',flush=True)
