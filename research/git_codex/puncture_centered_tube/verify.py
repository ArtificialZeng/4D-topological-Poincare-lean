"""One fresh actual centered tube target, reusing frozen DS006/007, recenter and primitive peer."""
from pathlib import Path
from datetime import datetime,timezone
import json,hashlib,os,subprocess,time,re
W=Path(__file__).resolve().parent;ROOT=W.parents[2];E=W/'evidence';O=E/'objects';NM='PunctureCenteredTube';S=W/(NM+'.lean');L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182');T=L/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';B=W.parent/'deepseek_ds006_peer/gate_01';PP=W.parent/'puncture_ray_seed_primitive_peer';DP=W.parent/'deepseek_ds007_peer';RP=W.parent/'anchored_tube_recenter'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();read=lambda p:json.loads(Path(p).read_text())
assert not E.exists(),'Preserve formal attempts'
E.mkdir();O.mkdir();(E/'logs').mkdir();save=lambda n,v:(E/n).write_text(json.dumps(v,indent=2)+'\n')
base={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}};base['PYTHONDONTWRITEBYTECODE']='1';runs=[]
def run(label,p,env,out=None,zero=False):
 cmd=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=2000000']+(['--root='+str(W),str(p),'-o',str(out)] if out else ['--stdin'])
 start=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,input=None if out else p.read_text(),capture_output=True,text=True,timeout=300);txt=r.stdout+r.stderr;lp=E/'logs'/(label+'.log');lp.write_text(txt)
 runs.append({'label':label,'command':cmd,'source_sha256':sha(p),'exit_code':r.returncode,'seconds':time.monotonic()-start,'log_sha256':sha(lp),'diagnostic_bytes':len(txt.encode())});save('runs.json',runs);print(label,r.returncode,len(txt.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',txt),txt[-14000:]
 if zero:assert not txt
 return txt
controls={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);v=sha(p);assert h is None or v==h,('Input drift',str(p),v,h);assert str(p) not in controls or controls[str(p)]==v;controls[str(p)]=v
bank=read(B/'evidence/actual-source-object-pairs.json');ledger={m:{'source':r['source'],'source_sha256':r['source_sha256'],'physical_object':r['physical_object'],'object_sha256':r['object_sha256'],'origin':str(B/'evidence/actual-source-object-pairs.json'),'role':'FROZEN_DS006_INDEPENDENT_BANK_REUSE_NOT_FRESH'} for m,r in bank.items()}
# The two explicitly independently rebuilt primitive modules replace any old cached choice.
for m,r in read(PP/'evidence/fresh-source-object-pairs.json').items():
 ledger[m]={'source':r['source'],'source_sha256':r['source_sha256'],'physical_object':r['physical_object'] if 'physical_object' in r else r['selected_object'],'object_sha256':r['object_sha256'],'origin':str(PP/'FINAL_REVIEW_FREEZE.json'),'role':'PRIMITIVE_NONAUTHOR_FRESH2_PEER_REUSE_NOT_FRESH_THIS_GATE'}
roots=[(ROOT/'coord/milestones/DS-007-ROOT-PEER/20261018T144048Z/verification.json','ROOT_DS007_INDEPENDENT_SOURCE_REVIEW_AND_FRESH5_REUSE'),(ROOT/'coord/milestones/CX-RECENTER-ROOT-PEER/20261018T144611Z/verification.json','ROOT_VERIFIED_RECENTER_FRESH1_REUSE')]
for receipt,role in roots:
 d=read(receipt);pin(receipt)
 for row in d['sources']:
  m=row['module'];src=ROOT/row['path'];pin(src,row['sha256']);keys=[p for p in d['target_object_hashes'] if Path(p).name==m+'.olean'];assert len(keys)==1
  obj=ROOT/keys[0];pin(obj,d['target_object_hashes'][keys[0]])
  ledger[m]={'source':str(src),'source_sha256':row['sha256'],'physical_object':str(obj),'object_sha256':sha(obj),'origin':str(receipt),'role':role}
prior=E/'PriorLoader.input';prior.write_text('\n'.join(l for l in S.read_text().splitlines() if l.startswith('import '))+'''
import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
txt=run('prior-loader',prior,dict(base,LEAN_PATH=str(W/'development/objects')));loaded={}
for ln in txt.splitlines():
 if ln.startswith('LOAD\t'):
  _,m,p=ln.split('\t');assert m not in loaded;loaded[m]=p
assert NM not in loaded
pairs={};aliases={}
for m,p in loaded.items():
 assert m in ledger,('No source/main provenance',m,p)
 r=ledger[m];obj=Path(p).resolve(strict=True);src=Path(r['source']);pin(src,r['source_sha256']);pin(obj,r['object_sha256'])
 target=O/Path(*m.split('.')).with_suffix('.olean');target.parent.mkdir(parents=True,exist_ok=True);family=[]
 for q in sorted(obj.parent.glob(obj.stem+'.*')):
  if q.name==obj.name or q.name.endswith(('.olean.private','.olean.server','.ir','.ir.sig','.ilean')):
   to=target.parent/q.name;assert not to.exists() and not to.is_symlink();to.symlink_to(q);pin(q);aliases[str(to)]=str(q.resolve());family.append({'selected':str(to),'physical':str(q.resolve()),'sha256':sha(q)})
 assert target.is_symlink();pairs[m]=dict(r,physical_object=str(obj),selected_object=str(target),family=family)
assert not (O/(NM+'.olean')).exists()
cfg={'tool':str(T),'tool_sha256':sha(T),'LEAN_PATH':str(O),'fresh_targets':[NM],'fresh_slot_initially_empty':True,'development_target_fallback':False,'old_source_main_unpaired':0,'source_sha256':sha(S),'original_puncture_topology_preserved':True,'original_M_inputs':'T2 + E4 ChartedSpace','original_P_inputs':'MetrizableSpace + ContractibleSpace; atlas derived from Opens','root_and_peer_prerequisites':roots[0][0].as_posix()}
save('environment.json',cfg);save('inherited-source-object-pairs.json',pairs);save('namespace-aliases.json',aliases)
# Freeze exact prerequisite manifests without mistaking author raw state labels for opposite-owner acceptance.
for f in [B/'FINAL_REVIEW_FREEZE.json',B/'verification.json',B/'evidence/actual-source-object-pairs.json',DP/'FINAL_REVIEW_FREEZE.json',DP/'verification.json',DP/'SOURCE_CAPTURE.json',RP/'FINAL_FREEZE.json',RP/'verification.json',PP/'FINAL_REVIEW_FREEZE.json',PP/'verification.json',PP/'evidence/fresh-source-object-pairs.json',PP/'evidence/inherited-source-object-pairs.json']:pin(f)
reader=E/'AllOwned.input';reader.write_text('''import PunctureCenteredTube
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   if env.header.moduleNames[i.toNat]! == `PunctureCenteredTube then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#print Poincare4D.PunctureCenteredTube.exists_centered_puncture_chart
#print Poincare4D.PunctureCenteredTube.exists_original_point_omission
#print Poincare4D.PunctureCenteredTube.exists_original_neighborhood_omission
#print axioms Poincare4D.PunctureCenteredTube.exists_original_neighborhood_omission
''')
for p in [T,S,Path(__file__),W/'SOURCE_FREEZE.json',prior,reader,E/'environment.json',E/'inherited-source-object-pairs.json',E/'namespace-aliases.json']:pin(p)
assert read(W/'SOURCE_FREEZE.json')['sha256']==sha(S)
save('hashes-before.json',controls);env=dict(base,LEAN_PATH=str(O));run('fresh-PunctureCenteredTube',S,env,out=O/(NM+'.olean'),zero=True);txt=run('native-all-owned',reader,env);actual={};decl=[]
for ln in txt.splitlines():
 if ln.startswith('LOAD\t'):
  _,m,p=ln.split('\t');assert m not in actual;actual[m]=p
 elif ln.startswith('DECL\t'):
  _,n,internal,private,axs=ln.split('\t');decl.append({'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert set(actual)==set(pairs)|{NM}
for m,p in actual.items():
 assert p==str(O/Path(*m.split('.')).with_suffix('.olean')),(m,p)
 if m!=NM:assert str(Path(p).resolve())==pairs[m]['physical_object'] and sha(p)==pairs[m]['object_sha256']
assert decl and len({d['name'] for d in decl})==len(decl)
for p,h in controls.items():assert sha(p)==h,('Read-only input changed',p)
for p,t in aliases.items():assert Path(p).is_symlink() and str(Path(p).resolve())==t
save('hashes-after.json',{p:sha(p) for p in controls});save('actual-loader.json',actual);save('all-owned.json',decl)
newobj=O/(NM+'.olean');save('fresh-source-object-pairs.json',{NM:{'source':str(S),'source_sha256':sha(S),'physical_object':str(newobj),'object_sha256':sha(newobj),'family':{str(q):sha(q) for q in O.glob(NM+'.*') if q.is_file() and not q.is_symlink()}}})
roles={}
for r in pairs.values():roles[r['role']]=roles.get(r['role'],0)+1
v={'pass':True,'status':'AUTHOR_ACTUAL_ORIGINAL_CENTERED_PUNCTURE_TUBE_AND_SINGLETON_OMISSION_PASS','at':datetime.now(timezone.utc).isoformat(),'source_sha256':sha(S),'source_lines':len(S.read_text().splitlines()),'fresh_sources':1,'source_diagnostics':0,'all_owned':len(decl),'public':sum(not d['internal'] and not d['private'] for d in decl),'private':sum(d['private'] for d in decl),'internal':sum(d['internal'] for d in decl),'all_private_generated_included':True,'std3_only':True,'strict_safety':True,'actual_loader':len(actual),'old_loader':len(pairs),'controlled_hashes':len(controls),'old_unpaired_source_main':0,'old_reuse_roles':roles,'old_library_rebuilt':False,'supplied_r_F_H_e_or_seed_membership':False,'original_subtype_topology':True,'puncture_metrizability_contractibility_explicit':True,'whole_family_claimed':False,'opposite_or_root_acceptance_claimed':False,'runs':runs}
save('verification.json',v);print(json.dumps({k:v[k] for k in ['status','all_owned','public','private','actual_loader','controlled_hashes','old_reuse_roles']},indent=2),flush=True)
