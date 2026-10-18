"""Fresh primitive seed + verbatim Inversion.Basic, with only exact old-bank reuse."""
from pathlib import Path
from datetime import datetime,timezone
import json,hashlib,os,subprocess,time,re
W=Path(__file__).resolve().parent;E=W/'evidence';O=E/'objects';L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182');T=L/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';B=L/'stable435/formal/.lake/packages/mathlib';N=W.parent/'newman_reference_build';NM='PunctureRaySeedPrimitive';RM='Mathlib.Geometry.Euclidean.Inversion.Basic';S=W/(NM+'.lean');R=B/Path(*RM.split('.')).with_suffix('.lean');fresh=[RM,NM]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();read=lambda p:json.loads(Path(p).read_text())
assert not E.exists(),'Never overwrite formal evidence'
E.mkdir();O.mkdir();(E/'logs').mkdir();save=lambda n,v:(E/n).write_text(json.dumps(v,indent=2)+'\n')
base={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}};base['PYTHONDONTWRITEBYTECODE']='1';runs=[]
def run(label,p,env,out=None,root=None,zero=False):
 cmd=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=2000000']+(['--root='+str(root or W),str(p),'-o',str(out)] if out else ['--stdin'])
 start=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,input=None if out else p.read_text(),capture_output=True,text=True,timeout=300);txt=r.stdout+r.stderr;lp=E/'logs'/(label+'.log');lp.write_text(txt)
 runs.append({'label':label,'command':cmd,'source_sha256':sha(p),'exit_code':r.returncode,'seconds':time.monotonic()-start,'log_sha256':sha(lp),'diagnostic_bytes':len(txt.encode())});save('runs.json',runs);print(label,r.returncode,len(txt.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',txt),txt[-12000:]
 if zero:assert not txt
 return txt
imports=[l for l in S.read_text().splitlines() if l.startswith('import ')]
prior=E/'PriorLoader.input';prior.write_text('\n'.join(imports)+'''
import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
txt=run('prior-loader',prior,dict(base,LEAN_PATH=str(W/'development/objects')));oldload={}
for ln in txt.splitlines():
 if ln.startswith('LOAD\t'):
  _,m,p=ln.split('\t');assert m not in oldload;oldload[m]=p
assert NM not in oldload and RM in oldload
bank=read(N/'build-01/actual-source-object-pairs.json');pairs={};aliases={};controls={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);v=sha(p);assert h is None or v==h,('Drift',str(p),v,h);assert str(p) not in controls or controls[str(p)]==v;controls[str(p)]=v
for m,p in oldload.items():
 if m==RM:continue
 assert m in bank,('Unconfirmed OLD module',m,p)
 r=bank[m];obj=Path(p).resolve(strict=True);src=Path(r['source']);pin(src,r['source_sha256']);pin(obj,r['object_sha256'])
 assert not m.startswith(('DifferentialGeometry.','Poincare4D.','PoincareLib.')),('Unintended project dependency',m)
 target=O/Path(*m.split('.')).with_suffix('.olean');target.parent.mkdir(parents=True,exist_ok=True);family=[]
 for q in sorted(obj.parent.glob(obj.stem+'.*')):
  if q.name==obj.name or q.name.endswith(('.olean.private','.olean.server','.ir','.ir.sig','.ilean')):
   to=target.parent/q.name;assert not to.exists() and not to.is_symlink();to.symlink_to(q);pin(q);aliases[str(to)]=str(q.resolve());family.append({'selected':str(to),'physical':str(q.resolve()),'sha256':sha(q)})
 assert target.is_symlink()
 pairs[m]={'source':str(src.resolve()),'source_sha256':sha(src),'selected_object':str(target),'physical_object':str(obj),'object_sha256':sha(obj),'prior_bank':str(N/'build-01/actual-source-object-pairs.json'),'prior_role':r['role'],'role':'EXACT_FROZEN_PRIOR_SOURCE_MAIN_PAIR_REUSE_NOT_FRESH','family':family}
for m in fresh:
 target=O/Path(*m.split('.')).with_suffix('.olean');target.parent.mkdir(parents=True,exist_ok=True);assert not target.exists() and not target.is_symlink()
cfg={'schema':'primitive-puncture-seed-author-environment/v1','tool':str(T),'tool_sha256':sha(T),'LEAN_PATH':str(O),'fresh_order':fresh,'fresh_reference_source':str(R),'fresh_reference_source_sha256':sha(R),'fresh_source':str(S),'fresh_source_sha256':sha(S),'fresh_slots_initially_empty':True,'only_OLD_prior_bank_reuse':True,'unconfirmed_old_modules':0,'DG_or_Poincare_or_old_seed_imported':False,'development_new_object_fallback':False}
save('environment.json',cfg);save('inherited-source-object-pairs.json',pairs);save('namespace-aliases.json',aliases)
reader=E/'AllOwned.input';reader.write_text('''import PunctureRaySeedPrimitive
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let owners : Array Name := #[`Mathlib.Geometry.Euclidean.Inversion.Basic, `PunctureRaySeedPrimitive]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if owners.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected fresh declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#print Poincare4D.PunctureRaySeedPrimitive.exists_puncture_seed
#print Poincare4D.PunctureRaySeedPrimitive.exists_puncture_ray_seed
#print axioms Poincare4D.PunctureRaySeedPrimitive.exists_puncture_ray_seed
''')
for p in [T,S,R,W/'SOURCE_FREEZE.json',Path(__file__),prior,reader,E/'environment.json',E/'namespace-aliases.json',E/'inherited-source-object-pairs.json',N/'verification.json',N/'FINAL_FREEZE.json',N/'build-01/actual-source-object-pairs.json']:pin(p)
assert read(W/'SOURCE_FREEZE.json')['sha256']==sha(S)
save('hashes-before.json',controls);env=dict(base,LEAN_PATH=str(O))
run('fresh-verbatim-Inversion.Basic',R,env,out=O/Path(*RM.split('.')).with_suffix('.olean'),root=B,zero=True)
run('fresh-PunctureRaySeedPrimitive',S,env,out=O/(NM+'.olean'),zero=True)
txt=run('native-all-owned-two-modules',reader,env);actual={};decl=[]
for ln in txt.splitlines():
 if ln.startswith('LOAD\t'):
  _,m,p=ln.split('\t');assert m not in actual;actual[m]=p
 elif ln.startswith('DECL\t'):
  _,m,n,internal,private,axs=ln.split('\t');decl.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert set(actual)==set(pairs)|set(fresh)
for m,p in actual.items():
 assert p==str(O/Path(*m.split('.')).with_suffix('.olean')),(m,p)
 if m not in fresh:assert str(Path(p).resolve())==pairs[m]['physical_object'] and sha(p)==pairs[m]['object_sha256']
assert decl and len({d['name'] for d in decl})==len(decl)
for p,h in controls.items():assert sha(p)==h,('Read-only input changed',p)
for p,t in aliases.items():assert Path(p).is_symlink() and str(Path(p).resolve())==t
save('hashes-after.json',{p:sha(p) for p in controls});save('actual-loader.json',actual);save('all-owned.json',decl)
newpairs={}
for m,src,role in [(RM,R,'VERBATIM_MATHLIB_REFERENCE_FRESH_NOT_NEW_AUTHORED_MATH'),(NM,S,'NEW_ACTUAL_PUNCTURE_SEED_AUTHOR_SOURCE_FRESH')]:
 obj=O/Path(*m.split('.')).with_suffix('.olean');family={str(q):sha(q) for q in obj.parent.glob(obj.stem+'.*') if q.is_file() and not q.is_symlink()}
 newpairs[m]={'source':str(src),'source_sha256':sha(src),'selected_object':str(obj),'object_sha256':sha(obj),'family':family,'role':role}
save('fresh-source-object-pairs.json',newpairs)
counts={m:sum(d['module']==m for d in decl) for m in fresh};assert all(counts.values())
v={'pass':True,'status':'AUTHOR_PRIMITIVE_ACTUAL_PUNCTURE_SEED_AND_VERBATIM_REFERENCE_PASS','finished_utc':datetime.now(timezone.utc).isoformat(),'source_sha256':sha(S),'source_lines':len(S.read_text().splitlines()),'fresh_sources':2,'fresh_authored':1,'fresh_verbatim_references':1,'fresh_diagnostics':0,'all_owned':len(decl),'per_module_owned':counts,'all_private_generated_included':True,'public_authored':sum(d['module']==NM and not d['internal'] and not d['private'] for d in decl),'private_authored':sum(d['module']==NM and d['private'] for d in decl),'internal_authored':sum(d['module']==NM and d['internal'] for d in decl),'std3_only':True,'strict_own_safety':True,'actual_loader':len(actual),'old_loader':len(pairs),'unconfirmed_old_source_main_pairs':0,'all_old_source_main_match_frozen_prior_bank':True,'controlled_hashes':len(controls),'old_library_rebuilt':False,'DG_PoincareLib_or_old_seed_imported':False,'desired_F_or_properHalf_as_input':False,'compact_M_or_homotopy_sphere_input':False,'DS_structure_imported_or_redefined':False,'opposite_or_root_acceptance_claimed':False,'runs':runs}
save('verification.json',v);print(json.dumps({k:v[k] for k in ['status','all_owned','per_module_owned','actual_loader','old_loader','controlled_hashes','unconfirmed_old_source_main_pairs']},indent=2),flush=True)
