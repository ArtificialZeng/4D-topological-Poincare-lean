from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent
A=W.parent/'lashof_spatial_globalization'
M='SpatialNeighborhoodStability';SRC=A/(M+'.lean')
EV,OBJ=W/'evidence',W/'evidence/objects'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
assert not EV.exists(),'Never overwrite a gate attempt'
assert read(W/'SOURCE_FREEZE.json')['sources']=={str(SRC):sha(SRC)}
EV.mkdir();OBJ.mkdir();assert not list(OBJ.iterdir())
controls={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);v=sha(p);assert h is None or v==h,('Drift',str(p),v,h)
 assert str(p) not in controls or controls[str(p)]==v
 controls[str(p)]=v
af=A/'FINAL_FREEZE.json';pin(af,read(W/'SOURCE_FREEZE.json')['author_final_sha256'])
for k,r in read(af)['files'].items():
 q=Path(k);pin(q if q.is_absolute() else A/q,r['sha256'] if isinstance(r,dict) else r)
cfg=read(A/'evidence/environment.json')
paths=[Path(p) for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(W) and not Path(p).is_relative_to(A)]
assert all(p.is_dir() and not (p/(M+'.olean')).exists() for p in paths)
cfg.update(cwd=str(W),LEAN_PATH=':'.join(map(str,[OBJ,*paths])),scope='NONAUTHOR independent fresh1 spatial-domain stability only; actual native-only cache reused; exterior-preservation remains explicit; no original manifold chart assembly/globalB claim',own_prefix_initially_empty=True,target_fallback=False)
save=lambda n,d:(EV/n).write_text(json.dumps(d,indent=2)+'\n')
save('environment.json',cfg)
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
env['LEAN_PATH']=cfg['LEAN_PATH'];env['PYTHONDONTWRITEBYTECODE']='1'
tool=Path(cfg['tool']).resolve(strict=True)
version=subprocess.check_output([str(tool),'--version'],env=env,text=True,timeout=30).strip()
assert version=='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
runs=[]
def run(label,p,out=None):
 argv=[str(tool),'-DautoImplicit=false','-DmaxHeartbeats=8000000']
 argv+=['--root='+str(A),str(p),'-o',str(out)] if out else ['--stdin']
 t=time.monotonic();r=subprocess.run(argv,cwd=W,env=env,input=None if out else p.read_text(),text=True,capture_output=True,timeout=300)
 s=r.stdout+r.stderr;(EV/(label+'.log')).write_text(s)
 runs.append({'label':label,'command':argv,'exit_code':r.returncode,'seconds':time.monotonic()-t,'input_sha256':sha(p),'log_sha256':sha(EV/(label+'.log')),'object_sha256':sha(out) if out and out.exists() else None})
 save('runs.json',runs);print(label,r.returncode,len(s.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',s),s[-10000:]
 if out:assert not s
 return s
priorinput=EV/'PriorLoader.input';priorinput.write_text('''import Mathlib.Topology.LocallyFinite
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic
import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
log=run('prior-loader',priorinput)
prior=dict(l.split('\t')[1:] for l in log.splitlines() if l.startswith('LOAD\t'))
assert M not in prior and not any(m.startswith(('Poincare4D','Lashof','EdwardsKirby')) for m in prior)
bankfile=W.parent/'horn_handle_transport_peer/evidence/inherited-source-object-pairs.json';pin(bankfile)
bank=read(bankfile);pairs={}
for m,selected in prior.items():
 assert m in bank,('Missing prior source/main record',m)
 r=bank[m];physical=Path(selected).resolve(strict=True)
 assert str(physical)==r['physical_object']
 pin(r['source'],r['source_sha256']);pin(physical,r['object_sha256'])
 pairs[m]={'source':r['source'],'source_sha256':r['source_sha256'],'selected_object':selected,'physical_object':str(physical),'object_sha256':r['object_sha256'],'provenance':str(bankfile),'role':'EXACT_EXISTING_NATIVE_SOURCE_MAIN_MATCH; not rebuilt or reaccepted'}
ap=A/'evidence/inherited-source-object-pairs.json';pin(ap);assert pairs==read(ap)
save('inherited-source-object-pairs.json',pairs)
reader=EV/'AllOwned.input';reader.write_text('''import SpatialNeighborhoodStability
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if owner == `SpatialNeighborhoodStability then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected target {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#print LashofSpatialGlobalization.exists_uniform_spatial_neighborhood
#print axioms LashofSpatialGlobalization.exists_uniform_spatial_neighborhood
#check LashofSpatialGlobalization.nontrivial_spatial_shrink_example
''')
for p in [SRC,W/'SOURCE_FREEZE.json',W/'REVIEW_TARGET.md',W/'SEMANTIC_REVIEW.md',Path(__file__),tool,priorinput,reader,EV/'environment.json']:pin(p)
save('hashes-before.json',controls)
run(M,SRC,OBJ/(M+'.olean'));audit=run('native-all-owned',reader)
actual,decls={},[]
for l in audit.splitlines():
 if l.startswith('LOAD\t'):
  _,m,p=l.split('\t');assert m not in actual;actual[m]=p
 elif l.startswith('DECL\t'):
  _,m,n,internal,private,axs=l.split('\t');decls.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert set(actual)==set(prior)|{M} and actual[M]==str(OBJ/(M+'.olean'))
for m,p in prior.items():assert actual[m]==p and str(Path(p).resolve())==pairs[m]['physical_object']
assert decls and len({d['name'] for d in decls})==len(decls)
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
save('actual-loader.json',actual);save('all-owned.json',decls)
v={'status':'NONAUTHOR_INDEPENDENT_FRESH1_ALL_OWNED_PASS','pass':True,'at':datetime.now(timezone.utc).isoformat(),'sources':{str(SRC):sha(SRC)},'source_order':[M],'source_lines':len(SRC.read_text().splitlines()),'tool_version':version,'fresh_whole_sources':1,'source_diagnostics':0,'all_owned':len(decls),'ordinary_public':sum(not d['internal'] and not d['private'] for d in decls),'private':sum(d['private'] for d in decls),'internal_including_private':sum(d['internal'] for d in decls),'std3_only':True,'strict_safety':True,'all_private_generated_included':True,'own_prefix_initially_empty':True,'target_fallback':False,'objects':{M:{'path':str(OBJ/(M+'.olean')),'sha256':sha(OBJ/(M+'.olean'))}},'actual_loader_count':len(actual),'inherited_source_main_pairs':len(pairs),'all_exactly_match_prior_native_bank':True,'hash_controls':len(controls),'all_hashes_fixed':True,'native_only_no_flat_or_canonical_contract_import':True,'no_global_geometry_or_B_proof_claimed':True,'no_new_old_closure_acceptance':True,'reviewer_is_target_author':False,'internal_Codex_nonauthor_review':True,'no_Claude_or_root_acceptance_claimed':True,'Git_operations':False,'runs':runs}
save('verification.json',v);(W/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','all_owned','actual_loader_count','inherited_source_main_pairs','hash_controls']},indent=2),flush=True)
