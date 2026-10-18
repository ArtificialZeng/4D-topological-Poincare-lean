"""Nonauthor whole-horn transport fresh2, with actual inherited source/object locks."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent
A=W.parent/'horn_handle_transport'
P3=W.parent/'three_handle_lifting_peer'
PAIR=W.parent/'simplex_horn_pair_peer'
MODS=['HornHandleTransport','ThreeHandleHornExtension']
SOURCES=[A/(m+'.lean') for m in MODS]
EV,OBJ=W/'evidence',W/'evidence/objects'
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert not EV.exists(),'Never overwrite a gate attempt'
assert read(W/'SOURCE_LOCK.json')['targets']=={str(p):sha(p) for p in SOURCES}
controls={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);actual=sha(p)
 assert h is None or h==actual,('Frozen drift',str(p),actual,h)
 assert str(p) not in controls or controls[str(p)]==actual
 controls[str(p)]=actual

def freeze(folder,name):
 p=folder/name;pin(p);f=read(p)
 for rel,row in f['files'].items():
  q=Path(rel);q=q if q.is_absolute() else folder/q
  pin(q,row['sha256'] if isinstance(row,dict) else row)
 return len(f['files'])

pin(A/'FINAL_FREEZE.json','117fc27ba03a67b58dfa0710dfd3d0a8c061094169bc8b07ca937cc8f853ac5c')
pin(A/'evidence/verification.json','b473947ac71d2c0f601478a97caf597559ee0b5513ba9fd88478a9908efdf1b0')
freeze_counts={str(p):freeze(p,n) for p,n in [(A,'FINAL_FREEZE.json'),(P3,'FINAL_REVIEW_FREEZE.json'),(PAIR,'FINAL_REVIEW_FREEZE.json')]}
av=read(A/'evidence/verification.json');assert av['all_owned_count']==2
assert av['sources']=={str(p):sha(p) for p in SOURCES}
old=read(A/'evidence/old-object-lock.json');pin(A/'evidence/old-object-lock.json')
source_banks={}
for file in [P3/'evidence/old-source-object-lock.json',PAIR/'evidence/inherited-source-object-pairs.json']:
 pin(file)
 for m,row in read(file).items():
  oh=row.get('object_sha256',row.get('sha256_before',row.get('object_sha256_before')))
  assert row.get('source') and row.get('source_sha256') and oh
  source_banks.setdefault(m,[]).append({'source':row['source'],'source_sha256':row['source_sha256'],'object_sha256':oh,'provenance':str(file),'role':row.get('scope',row.get('role','previous exact source/main-object snapshot; no new whole-library acceptance'))})
for folder in [P3,PAIR]:
 v=read(folder/'evidence/verification.json')
 for k,value in v['sources'].items():
  src,h=(k,value) if isinstance(value,str) else (value['source'],value['sha256'])
  m=Path(src).stem;obj=folder/'evidence/objects'/(m+'.olean')
  assert str(obj.resolve()) in controls
  pin(src,h)
  source_banks.setdefault(m,[]).insert(0,{'source':src,'source_sha256':h,'object_sha256':sha(obj),'provenance':str(folder/'FINAL_REVIEW_FREEZE.json'),'role':'FROZEN_INTERNAL_NONAUTHOR_FRESH_TARGET; prior foundational roles retained'})

cfg=read(A/'evidence/environment.json')
paths=[Path(p) for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(A)]
assert all(p.is_dir() and not (p/(m+'.olean')).exists() for p in paths for m in MODS)
EV.mkdir();OBJ.mkdir();assert not list(OBJ.iterdir())
cfg.update(cwd=str(W),LEAN_PATH=':'.join(map(str,[OBJ,*paths])),scope='NONAUTHOR fresh2 whole-horn transport and actual p3 consumer; p3-prerequisite reviewer authorship disclosed, old closure reused',own_prefix_initially_empty=True,author_target_fallback=False)
save=lambda n,d:(EV/n).write_text(json.dumps(d,indent=2)+'\n')
save('environment.json',cfg)
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
env.update(LEAN_PATH=cfg['LEAN_PATH'],PYTHONDONTWRITEBYTECODE='1')
tool=Path(cfg['tool']).resolve(strict=True)
version=subprocess.check_output([str(tool),'--version'],env=env,text=True,timeout=30).strip()
assert version=='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
runs=[]
def run(label,path,output=None):
 argv=[str(tool),'-DautoImplicit=false','-DmaxHeartbeats=8000000']
 argv+=['--root='+str(A),str(path),'-o',str(output)] if output else ['--stdin']
 t=time.monotonic();r=subprocess.run(argv,cwd=W,env=env,input=None if output else path.read_text(),text=True,capture_output=True,timeout=300)
 s=r.stdout+r.stderr;(EV/(label+'.log')).write_text(s)
 runs.append({'label':label,'command':argv,'exit_code':r.returncode,'seconds':time.monotonic()-t,'input_sha256':sha(path),'log_sha256':sha(EV/(label+'.log')),'object_sha256':sha(output) if output and output.exists() else None})
 save('runs.json',runs);print(label,r.returncode,len(s.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',s),s[-12000:]
 if output:assert not s
 return s

priorinput=EV/'PriorLoader.input';priorinput.write_text('''import SimplexHornPair
import ParameterBaseChange
import OriginalCubicalThreeHandleBinding
import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
log=run('prior-loader',priorinput)
prior=dict(l.split('\t')[1:] for l in log.splitlines() if l.startswith('LOAD\t'))
assert set(prior)==set(old) and not set(prior).intersection(MODS)
assert 'LashofHandleContract' in prior and not any(m.endswith('.LashofHandleContract') for m in prior)
for m in ['CubeSimplex','SimplexHornPair']:assert prior[m]==str(PAIR/'evidence/objects'/(m+'.olean'))
for m in read(P3/'evidence/verification.json')['source_order']:assert prior[m]==str(P3/'evidence/objects'/(m+'.olean'))
pairs={}
for m,selected in prior.items():
 physical=Path(selected).resolve(strict=True);r=old[m]
 assert str(physical)==r['physical_object'] and selected==r['selected_object']
 pin(physical,r['sha256_before'])
 options=[v for v in source_banks.get(m,[]) if v['object_sha256']==r['sha256_before']]
 assert options,('Missing exact inherited source record',m)
 row=options[0];pin(row['source'],row['source_sha256'])
 pairs[m]={'source':row['source'],'source_sha256':row['source_sha256'],'selected_object':selected,'physical_object':str(physical),'object_sha256':r['sha256_before'],'source_provenance':row['provenance'],'source_role':row['role'],'object_provenance':str(A/'evidence/old-object-lock.json'),'original_object_match':r['matches_frozen_inventory']}
save('inherited-source-object-pairs.json',pairs)
reader=EV/'AllOwned.input';reader.write_text('''import HornHandleTransport
import ThreeHandleHornExtension
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`HornHandleTransport, `ThreeHandleHornExtension]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected target {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check @LashofHornHandleTransport.exists_horn_extension
#print LashofThreeHandleHornExtension.exists_original_horn_extension
#print axioms LashofThreeHandleHornExtension.exists_original_horn_extension
''')
for p in [*SOURCES,W/'SOURCE_LOCK.json',W/'TARGET.md',W/'SEMANTIC_REVIEW.md',Path(__file__),tool,priorinput,reader,EV/'environment.json']:pin(p)
save('hashes-before.json',controls)
for m,p in zip(MODS,SOURCES):run(m,p,OBJ/(m+'.olean'))
audit=run('native-all-owned',reader)
actual,decls={},[]
for l in audit.splitlines():
 if l.startswith('LOAD\t'):
  _,m,p=l.split('\t');assert m not in actual;actual[m]=p
 elif l.startswith('DECL\t'):
  _,m,n,internal,private,axs=l.split('\t');decls.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert set(actual)==set(prior)|set(MODS)
for m in MODS:assert actual[m]==str(OBJ/(m+'.olean')) and any(d['module']==m for d in decls)
for m,p in prior.items():assert actual[m]==p and str(Path(p).resolve())==pairs[m]['physical_object']
assert len({d['name'] for d in decls})==len(decls)
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
save('actual-loader.json',actual);save('all-owned.json',decls)
v={'status':'NONAUTHOR_FRESH2_ALL_OWNED_PASS','pass':True,'at':datetime.now(timezone.utc).isoformat(),'sources':{str(p):sha(p) for p in SOURCES},'source_order':MODS,'source_lines':{p.stem:len(p.read_text().splitlines()) for p in SOURCES},'tool_version':version,'fresh_whole_sources':2,'source_diagnostics':0,'all_owned':len(decls),'owned_by_module':{m:sum(d['module']==m for d in decls) for m in MODS},'ordinary_public':sum(not d['internal'] and not d['private'] for d in decls),'private':sum(d['private'] for d in decls),'internal_including_private':sum(d['internal'] for d in decls),'all_private_generated_included':True,'std3_only':True,'strict_safety':True,'own_prefix_initially_empty':True,'author_or_development_target_fallback':False,'objects':{m:{'path':str(OBJ/(m+'.olean')),'sha256':sha(OBJ/(m+'.olean'))} for m in MODS},'actual_loader_count':len(actual),'inherited_source_main_object_pairs':len(pairs),'locked_source_object_control_files':len(controls),'all_hashes_fixed':True,'frozen_artifact_counts':freeze_counts,'reviewer_authored_targets':False,'reviewer_authored_p3_prerequisites_and_some_older_helpers':True,'generic_hlift_premise_explicit':True,'concrete_p3_consumer_no_hlift_or_pair_premise':True,'whole_horn_original_f_same_g_common_germ':True,'true_total_RegularFamily_reparam':True,'all_m_including_zero':True,'single_flat_contract_identity':True,'generic_factorization_opposite_pending':True,'whole_old_closure_rebuilt_or_newly_reviewed':False,'all_old_companions_rehashed':False,'root_or_Claude_acceptance_claimed':False,'full_B_Kan_S2_Poincare_claimed':False,'Git_operations':False,'runs':runs}
save('verification.json',v);(W/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','all_owned','owned_by_module','actual_loader_count','inherited_source_main_object_pairs','locked_source_object_control_files']},indent=2),flush=True)
