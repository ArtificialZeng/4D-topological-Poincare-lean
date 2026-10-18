"""Lock ROOT_ACCEPTED prerequisite pairs; no mathematical source edits or rebuilds."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;ROOT=W.parents[3]
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel=lambda p:str(Path(p).absolute().relative_to(ROOT))
abs_=lambda p:Path(p)if Path(p).is_absolute()else ROOT/p
save=lambda n,d:(W/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
PACKS=[
 ROOT/'research/parallel_codex/lashof_cube_extension/independent-review',
 ROOT/'research/terminal_codex_wave_20261018/periodic_lift/resume-015']
controls={};frozen={};packs=[];candidates={}
authorlock=read(W/'AUTHOR_INPUT_LOCK.json');assert authorlock['status']=='AUTHOR_FINAL_FROZEN_AND_CHECKED'
for name,h in authorlock['files'].items():
 p=ROOT/name;assert sha(p)==h,('author final artifact drift',name)
 controls[name]=h
controls[rel(W/'AUTHOR_INPUT_LOCK.json')]=sha(W/'AUTHOR_INPUT_LOCK.json')
for name,h in read(W/'REVIEW_INPUTS.json')['primary_scans'].items():
 assert sha(ROOT/name)==h;controls[name]=h
for name in ['PROOF_NOTES.md','PROOF_TEMPLATE_PROVENANCE.json']:
 p=W.parent/name;controls[rel(p)]=sha(p)
for peer in PACKS:
 receipt=peer/'root-acceptance.json'
 assert receipt.is_file(),('ROOT_ACCEPTED receipt pending',str(peer))
 r=read(receipt);assert r['status']=='ROOT_ACCEPTED',r['status']
 vfile=peer/'verification.json'
 if not vfile.exists():vfile=peer/'evidence/verification.json'
 v=read(vfile);assert v.get('pass',v.get('pass_result',False)) is True
 if v.get('status'):assert 'PASS'in v['status']
 finals=[peer/n for n in ['FINAL_REVIEW_FREEZE.json','FINAL_FREEZE.json']if(peer/n).is_file()]
 assert len(finals)==1,('unexpected final freeze',str(peer),finals)
 final=finals[0];f=read(final)
 assert r.get('verification_sha256',sha(vfile))==sha(vfile),('receipt verification mismatch',str(peer))
 assert r.get('final_freeze_sha256',sha(final))==sha(final),('receipt freeze mismatch',str(peer))
 for p in [receipt,vfile,final,peer/'REPORT.md']:
  controls[rel(p)]=sha(p)
 frozen_files=f.get('files',f.get('artifacts',{}));assert frozen_files
 for name,h in frozen_files.items():
  p=Path(name)
  if not p.is_absolute():p=ROOT/p if p.parts[0]in ['research','stable435','toolchains']else peer/p
  assert p.is_file()and sha(p)==h,('accepted frozen artifact drift',str(p))
  frozen[rel(p)]=h
 ev=peer/'evidence'
 hf=next(ev/n for n in ['real-headers.json','headers.json']if(ev/n).exists())
 lf=ev/'actual-loader.json';assert lf.exists(),('accepted actual-loader pending',str(peer))
 af=ev/'hashes-after.json';hashes={str(abs_(p).resolve()):h for p,h in read(af).items()}
 headers=read(hf);loader=read(lf)
 # Root5 intentionally did not rehash all inherited native companions. Their
 # exact old accepted digests remain in its frozen per-module provenance table.
 pm=ev/'accepted-prerequisite-match.json'
 if pm.exists():
  controls[rel(pm)]=sha(pm)
  for item in read(pm).values():
   for name,h in item.get('accepted_artifacts',item.get('artifacts',{})).items():
    key=str(abs_(name).resolve())
    assert key not in hashes or hashes[key]==h,('conflicting accepted companion digest',name)
    hashes[key]=h
 for p in [hf,lf,af]:controls[rel(p)]=sha(p)
 assert set(headers)==set(loader)
 for m,d in loader.items():
  raw=headers[m];s=abs_(raw['source']if isinstance(raw,dict)else raw).resolve()
  o=Path(d.get('resolved_path',d.get('physical_object',d['selected_path']))).resolve()
  assert str(s)in hashes,('source absent frozen hashes',m,str(peer))
  row=dict(source=rel(s),source_sha256=hashes[str(s)],object=str(o),object_sha256=d['sha256'],
   accepted_peer=rel(peer),accepted_loader=rel(lf),accepted_headers=rel(hf))
  # Companion digests are copied from accepted maps, not rehashed globally here.
  family={o,*o.parent.glob(o.name+'.*'),*o.parent.glob(o.stem+'.ir*'),*o.parent.glob(o.stem+'.ilean')}
  arts={}
  for a in family:
   if not a.is_file():continue
   a=a.resolve()
   if a==o:arts[rel(a)]=d['sha256']
   else:
    assert str(a)in hashes,('companion absent accepted hash map',m,str(a),str(peer))
    arts[rel(a)]=hashes[str(a)]
  row['artifacts']=arts
  if m in candidates:
   old=candidates[m]
   assert old['source']==row['source']and old['source_sha256']==row['source_sha256'],('conflicting accepted source',m)
   assert old['object_sha256']==row['object_sha256'],('conflicting accepted proof object',m)
   old['accepted_alternatives'].append(row)
  else:
   row['accepted_alternatives']=[];candidates[m]=row
 packs.append(dict(peer=rel(peer),root_receipt_sha256=sha(receipt),verification_sha256=sha(vfile),
   final_freeze_sha256=sha(final),frozen_artifacts_checked=len(frozen_files),loaded_modules=len(loader)))
sourcefreeze=ROOT/'research/parallel_codex/lashof_boundary_stationary_extension/SOURCE_FREEZE.json';sources=read(sourcefreeze)['sources']
mods=list(sources);assert mods==['UniformLocalTimeRelativeSupport','BoundaryStationaryLocalExtension']
for m,d in sources.items():assert sha(ROOT/d['source'])==d['sha256']
spec=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
def imports(p):
 out=[];prelude=False
 for line in parser.without_comments(p.read_text()).splitlines():
  line=line.strip()
  if not line or line=='module':continue
  if line=='prelude':prelude=True;continue
  match=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not match:break
  out.extend(match[1].split())
 if not prelude and 'Init'not in out:out.insert(0,'Init')
 return out
resolved={}
def resolve(m):
 if m in resolved:return
 if m in sources:p=ROOT/sources[m]['source']
 else:
  assert m in candidates,('missing accepted module',m)
  row=candidates[m];p=ROOT/row['source'];assert sha(p)==row['source_sha256'],('accepted source drift',m)
 resolved[m]=p
 for dep in imports(p):resolve(dep)
for m in mods:resolve(m)
approved={m:candidates[m]for m in resolved if m not in mods}
# The actual overlay contains only certified reused modules; target five names never exist here.
overlay=W/'accepted-objects';overlay.mkdir(exist_ok=False);links={}
for m,d in approved.items():
 o=Path(d['object']);assert sha(o)==d['object_sha256'],('accepted main object drift',m)
 target=overlay.joinpath(*m.split('.')).with_suffix('.olean')
 target.parent.mkdir(parents=True,exist_ok=True)
 for art,h in d['artifacts'].items():
  a=ROOT/art;assert a.is_file()
  if '/research/'in str(a):assert sha(a)==h,('research companion drift',m,art)
  suffix=a.name[len(o.stem):]
  dest=target.with_name(target.stem+suffix)
  if dest.exists():assert dest.resolve()==a.resolve()
  else:dest.symlink_to(a.resolve())
  links[rel(dest)]=dict(physical_path=str(a.resolve()),accepted_sha256=h,module=m,
    digest_rechecked_now=(a==o or '/research/'in str(a)))
for m in mods:assert not(overlay/(m+'.olean')).exists()
controls[rel(sourcefreeze)]=sha(sourcefreeze)
for p in [W/'REVIEW_INPUTS.json',W/'SEMANTIC_REVIEW.md',Path(__file__)]:controls[rel(p)]=sha(p)
save('SOURCE_FREEZE.json',dict(source_order=mods,sources=sources,author_freeze_sha256=sha(sourcefreeze),
 mathematical_author='proper_joint_review',reviewer_authored_targets=[],prior_authorship_disclosed=True))
save('INPUT_LOCK.json',dict(status='EXACT_ROOT_ACCEPTED_PREREQUISITES_LOCKED',accepted_packs=packs,
 control_files=controls,frozen_artifacts=frozen,approved_modules=approved,
 old_closure_not_rebuilt=True,all_native_companion_digests_rehashed=False,
 reused_native_companion_hashes_covered_by_accepted_final_maps=True))
save('accepted-overlay.json',links)
save('environment.json',dict(tool=str(ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'),
 cwd=str(ROOT/'stable435/formal'),LEAN_PATH=str(overlay),
 scope='Independent fresh relative-support/boundary-stationary targets2; empty own objects prepended by runner; certified per-file reused closure overlay only.',
 reviewer_authored_targets=[],reviewer_authored_prerequisites=['FiniteParameterPasting','CubeParameters','CubicalExtensionInput','TheoremCAdapter'],
 no_author_current_target_fallback=True,old_closure_rebuilt=False))
print('LOCKED',len(approved),'modules',len(links),'artifact links',len(frozen),'accepted frozen files',flush=True)
