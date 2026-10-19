"""Fresh author gate for the concrete puncture seed; old inputs are read-only."""
from pathlib import Path
from datetime import datetime,timezone
import json,hashlib,os,subprocess,time,re
W=Path(__file__).resolve().parent;E=W/'evidence';O=E/'objects';L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
T=L/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';S=W/'PunctureRaySeed.lean'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
assert not E.exists(),'Keep all previous formal attempts'
E.mkdir();O.mkdir();(E/'logs').mkdir()
save=lambda n,d:(E/n).write_text(json.dumps(d,indent=2)+'\n')
base={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
base['PYTHONDONTWRITEBYTECODE']='1';runs=[]
def run(label,p,env,out=None,zero=False):
 cmd=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=2000000']
 cmd+=['--root='+str(W),str(p),'-o',str(out)] if out else ['--stdin']
 start=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,input=None if out else p.read_text(),capture_output=True,text=True,timeout=300)
 txt=r.stdout+r.stderr;lp=E/'logs'/(label+'.log');lp.write_text(txt)
 runs.append({'label':label,'command':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-start,'source_sha256':sha(p),'log':str(lp),'log_sha256':sha(lp),'diagnostic_bytes':len(txt.encode())})
 save('runs.json',runs);print(label,r.returncode,len(txt.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',txt),txt[-12000:]
 if zero:assert not txt
 return txt
prior=E/'PriorLoader.input';prior.write_text('''import Poincare4D.Freedman.Proper.TailInversion
import Mathlib.Analysis.SpecialFunctions.Exp
import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
dev=dict(base,LEAN_PATH=str(W/'development/objects'));txt=run('prior-loader-discovery',prior,dev)
loaded={}
for ln in txt.splitlines():
 if ln.startswith('LOAD\t'):
  _,m,p=ln.split('\t');assert m not in loaded;loaded[m]=p
assert 'PunctureRaySeed' not in loaded
N=W.parent/'newman_reference_build/build-01';newman=read(N/'actual-source-object-pairs.json')
C=L/'research/terminal_codex_wave_20261018/proper_flow_review/resume-007';canonical=read(C/'canonical-unchanged-inputs.json');canonical_sources=read(C/'root-completion/canonical-source-hashes.json')
controls={};aliases={};pairs={};counts={}
def pin(p,expected=None):
 p=Path(p).resolve(strict=True);v=sha(p)
 assert expected is None or v==expected,('Hash drift',str(p),v,expected)
 assert str(p) not in controls or controls[str(p)]==v
 controls[str(p)]=v
for m,p in loaded.items():
 obj=Path(p).resolve(strict=True)
 if m in newman and sha(obj)==newman[m]['object_sha256']:
  r=newman[m];src=Path(r['source']);pin(src,r['source_sha256']);role='EXACT_NEW_REFERENCE_OR_INHERITED_SOURCE_MAIN_PAIR_REUSE'
 elif m.startswith(('Poincare4D.','PoincareLib.')):
  src=L/'stable435/formal'/Path(*m.split('.')).with_suffix('.lean')
  rel=str(src.relative_to(L))
  expected=canonical_sources.get(rel,canonical.get(str(src)))
  assert expected is not None,('Canonical source not recorded',m,str(src))
  pin(src,expected)
  assert str(obj) in canonical and sha(obj)==canonical[str(obj)],('Canonical main not accepted',m,str(obj))
  role='EXACT_ACCEPTED_CANONICAL860_SOURCE_AND_NATIVE_MAIN_REUSE'
 else:
  s=str(obj)
  if '/.lake/build/lib/lean/' in s:
   pkg,rel=s.split('/.lake/build/lib/lean/',1);src=Path(pkg)/Path(rel).with_suffix('.lean')
  elif '/lib/lean/' in s:
   pkg,rel=s.split('/lib/lean/',1);src=Path(pkg)/'src/lean'/Path(rel).with_suffix('.lean')
  else:raise AssertionError(('Unknown source locator',m,s))
  pin(src);role='CURRENT_READONLY_NATIVE_SOURCE_MAIN_SNAPSHOT_NOT_RECOMPILED'
 pin(obj);counts[role]=counts.get(role,0)+1
 target=O/Path(*m.split('.')).with_suffix('.olean');target.parent.mkdir(parents=True,exist_ok=True)
 family=[]
 for q in sorted(obj.parent.glob(obj.stem+'.*')):
  if q.name==obj.name or q.name.endswith(('.olean.private','.olean.server','.ir','.ir.sig','.ilean')):
   to=target.parent/q.name;assert not to.exists() and not to.is_symlink();to.symlink_to(q);pin(q);aliases[str(to)]=str(q.resolve());family.append({'selected':str(to),'physical':str(q.resolve()),'sha256':sha(q)})
 assert target.is_symlink()
 pairs[m]={'source':str(src.resolve()),'source_sha256':sha(src),'selected_object':str(target),'physical_object':str(obj),'object_sha256':sha(obj),'role':role,'family':family,'fresh':False}
assert not (O/'PunctureRaySeed.olean').exists()
cfg={'schema':'puncture-ray-seed-environment/v1','tool':str(T),'tool_sha256':sha(T),'LEAN_PATH':str(O),'source':str(S),'source_sha256':sha(S),'fresh_targets':['PunctureRaySeed'],'empty_new_target_prefix':True,'development_or_DS_target_fallback':False,'old_libraries_rebuilt':False,'inherited_roles':counts}
save('environment.json',cfg);save('inherited-source-object-pairs.json',pairs);save('namespace-aliases.json',aliases)
reader=E/'AllOwned.input';reader.write_text('''import PunctureRaySeed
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
   if owner == `PunctureRaySeed then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#print Poincare4D.PunctureRaySeed.exists_puncture_seed
#print Poincare4D.PunctureRaySeed.exists_puncture_ray_seed
#print axioms Poincare4D.PunctureRaySeed.exists_puncture_ray_seed
''')
for p in [T,S,W/'SOURCE_FREEZE.json',Path(__file__),prior,reader,E/'environment.json',E/'inherited-source-object-pairs.json',E/'namespace-aliases.json',N/'verification.json',N.parent/'verification.json',N.parent/'FINAL_FREEZE.json',C/'canonical-verification.json',C/'root-acceptance.json',C/'canonical-unchanged-inputs.json',C/'root-completion/canonical-source-hashes.json']:
 pin(p)
assert read(W/'SOURCE_FREEZE.json')['sha256']==sha(S)
save('hashes-before.json',controls)
env=dict(base,LEAN_PATH=str(O));run('fresh-PunctureRaySeed',S,env,out=O/'PunctureRaySeed.olean',zero=True)
txt=run('native-all-owned',reader,env);actual={};decl=[]
for ln in txt.splitlines():
 if ln.startswith('LOAD\t'):
  _,m,p=ln.split('\t');assert m not in actual;actual[m]=p
 elif ln.startswith('DECL\t'):
  _,m,n,internal,private,axs=ln.split('\t');decl.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert set(actual)==set(loaded)|{'PunctureRaySeed'}
for m,p in actual.items():
 assert p==str(O/Path(*m.split('.')).with_suffix('.olean')),(m,p)
 if m!='PunctureRaySeed':assert str(Path(p).resolve())==pairs[m]['physical_object'] and sha(p)==pairs[m]['object_sha256']
assert decl and len({d['name'] for d in decl})==len(decl)
for p,h in controls.items():assert sha(p)==h,('Input changed during audit',p)
for p,t in aliases.items():assert Path(p).is_symlink() and str(Path(p).resolve())==t
save('hashes-after.json',{p:sha(p) for p in controls});save('actual-loader.json',actual);save('all-owned.json',decl)
fresh={str(p):sha(p) for p in sorted(O.glob('PunctureRaySeed.*')) if p.is_file() and not p.is_symlink()};save('fresh-object-artifacts.json',fresh)
v={'pass':True,'status':'AUTHOR_FRESH_ACTUAL_PUNCTURE_RAY_SEED_PASS','finished_utc':datetime.now(timezone.utc).isoformat(),'source_sha256':sha(S),'source_lines':len(S.read_text().splitlines()),'fresh_sources':1,'fresh_diagnostics':0,'all_owned':len(decl),'public':sum(not d['internal'] and not d['private'] for d in decl),'private':sum(d['private'] for d in decl),'internal':sum(d['internal'] for d in decl),'all_private_generated_included':True,'std3_only':True,'strict_safety':True,'actual_loader':len(actual),'old_loader':len(pairs),'inherited_roles':counts,'controlled_hashes':len(controls),'old_library_rebuilt':False,'DS_contract_imported_or_redefined':False,'desired_chart_or_properHalf_input':False,'general_manifold_compactness_assumed':False,'new_opposite_owner_acceptance':False,'old_cache_snapshot_is_not_new_proof_review':True,'source_object_exact_lock':True,'target_fallback':False,'runs':runs}
save('verification.json',v);print(json.dumps({k:v[k] for k in ['status','all_owned','actual_loader','controlled_hashes','inherited_roles']},indent=2),flush=True)
