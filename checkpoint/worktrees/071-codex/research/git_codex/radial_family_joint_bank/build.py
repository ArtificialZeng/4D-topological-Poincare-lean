"""Fresh exact affected closure; recorded immutable selection, no old-output fallback."""
from pathlib import Path
from datetime import datetime,timezone
from collections import Counter
import hashlib,json,re,os,subprocess,time,traceback
W=Path(__file__).resolve().parent;E=W/'fresh_gate_01';O=E/'objects';OLD=E/'old_objects'
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert not E.exists(),'Use an empty new prefix and retain every failed attempt'
E.mkdir();O.mkdir();OLD.mkdir();(E/'logs').mkdir()
controls={};aliases={};native={};runs=[]
def save(n,d):(E/n).write_text(json.dumps(d,indent=2)+'\n')
def pin(p,h=None):
 p=Path(p).resolve(strict=True);k=str(p)
 if k not in controls:controls[k]=sha(p)
 assert h is None or controls[k]==h,('input drift',k,h,controls[k])
try:
 pre=read(W/'PREPARATION_FREEZE.json');pin(W/'PREPARATION_FREEZE.json')
 for p,r in pre['files'].items():pin(W/p,r['sha256'])
 assert read(W/'impact-summary.json')['source_main_family_unpaired']==0
 order=read(W/'recompile-topological-order.json');allpairs=read(W/'selected-source-object-pairs.json');rows=read(W/'affected-source-bindings.json')
 assert len(order)==35 and len(allpairs)==5623 and set(order)==set(rows)
 old={}
 for m,r in allpairs.items():
  if m in rows:continue
  pin(r['source'],r['source_sha256']);pin(r['physical_object'],r['object_sha256'])
  fam=r['family'];fam=[{'physical':k,'sha256':v}for k,v in fam.items()]if isinstance(fam,dict)else fam
  fs=[]
  for f in fam:
   p=Path(f['physical']).resolve(strict=True);pin(p,f['sha256']);suffix=''.join(p.suffixes)
   assert suffix in {'.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean'},(m,p,suffix)
   dest=OLD/Path(*m.split('.')).with_suffix(suffix);dest.parent.mkdir(parents=True,exist_ok=True)
   assert not dest.exists()and not dest.is_symlink();dest.symlink_to(p)
   aliases[str(dest)]=str(p);native[str(p)]=f['sha256'];fs.append({'selected':str(dest),'physical':str(p),'sha256':f['sha256']})
  obj=OLD/Path(*m.split('.')).with_suffix('.olean');assert obj.resolve(strict=True)==Path(r['physical_object']).resolve(strict=True)
  old[m]=dict(r,selected_object=str(obj),family=fs,role='EXACT_RECORDED_IMMUTABLE_JOINT_SELECTION_UNAFFECTED')
 assert len(old)==5588
 for m,r in rows.items():
  pin(r['source'],r['source_sha256']);pin(W/r['source_snapshot'],r['source_sha256'])
  for base in [O,OLD]:
   for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
    p=base/Path(*m.split('.')).with_suffix(suffix);assert not p.exists()and not p.is_symlink(),('old affected family leaked',m,p)
 T=Path(read(W.parent/'ds012_ambient_radialization_peer/evidence/environment.json')['tool'])
 pin(T,'d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf');pin(__file__)
 env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
 env['LEAN_PATH']=str(O)+os.pathsep+str(OLD)
 v=subprocess.check_output([str(T),'--version'],env=env,text=True);assert 'version 4.35.0,'in v
 reader=E/'AllOwned.input'
 reader.write_text(''.join('import '+m+'\n'for m in order)+'''import Lean
set_option maxRecDepth 10000
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let owned : Array Name := #['''+','.join('`'+m for m in order)+''']
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 let mut seen : Std.HashMap Name ConstantInfo := {}
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for idx in [:env.header.moduleNames.size] do
  let owner := env.header.moduleNames[idx]!
  if owned.contains owner then
   let cs := env.header.moduleData[idx]!.constants
   liftIO <| IO.println s!"MODULECOUNT\\t{owner}\\t{cs.size}"
   for ci in cs do
    let n := ci.name
    if let some prior := seen[n]? then
     let eqInfo := prior == ci
     let eqType := reprStr prior.type == reprStr ci.type
     let eqValue := reprStr (prior.value? true) == reprStr (ci.value? true)
     liftIO <| IO.println s!"DUPLICATE\\t{n}\\t{eqInfo}\\t{eqType}\\t{eqValue}"
     unless eqInfo && eqType && eqValue do throwError "Nonidentical duplicate {n}"
    else seen := seen.insert n ci
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Strict fresh target safety rejected {owner}: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden target axioms {owner}: {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check @DSTubeModel.exists_ambient_radialization_gen
#check @DSTubeModel.exists_ambient_radialization
#check @GenericPuncturedRayFamily.exists_regular_ray_family
#check @PunctureClosedMargin.transportRegularRayChart
#check @PunctureClosedMargin.transport_family_geometry
#print axioms DSTubeModel.exists_ambient_radialization_gen
#print axioms GenericPuncturedRayFamily.exists_regular_ray_family
#print axioms PunctureClosedMargin.transportRegularRayChart
''');pin(reader)
 save('environment.json',{'tool':str(T),'tool_sha256':sha(T),'version':v.strip(),'LEAN_PATH':env['LEAN_PATH'],'fresh_sources':order,
 'initial_35_slots_empty':True,'old_35_families_all_excluded':True,'old_modules':len(old),'reference_version_selection':'DS015 frozen two reference roots',
 'no_current_only_source_or_object':True,'no_old_output_mutation':True,'DS012_frozen_commit':'9bc4a2b391bd41b812c7fffc122c6ac1150c4e89'})
 for n,x in [('inherited-source-object-pairs.json',old),('native-family-bindings.json',native),('namespace-aliases.json',aliases)]:save(n,x);pin(E/n)
 pin(E/'environment.json');save('hashes-before.json',controls)
 for m in order:
  src=W/rows[m]['source_snapshot'];out=O/Path(*m.split('.')).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
  argv=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=20000000','--root='+str(W/'source-snapshots'),str(src),'-o',str(out),'-i',str(out.with_suffix('.ilean'))]
  log=E/'logs'/(m+'.log');start=time.monotonic()
  with log.open('wb')as f:r=subprocess.run(argv,cwd=W,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=600)
  text=log.read_text();warnings=re.findall(r'(?m)^.*:\d+:\d+: warning:.*$',text)
  runs.append({'module':m,'argv':argv,'exit_code':r.returncode,'seconds':time.monotonic()-start,'source_sha256':sha(src),'object_sha256':sha(out)if out.exists()else None,'log_sha256':sha(log),'log_bytes':log.stat().st_size,'warning_headers':warnings})
  save('runs.json',runs);print('fresh',len(runs),'/',len(order),m,r.returncode,len(warnings),round(runs[-1]['seconds'],2),flush=True)
  assert r.returncode==0 and not re.search(r'\berror:|sorryAx|declaration uses .sorry.',text),('source compile failure',m,text[-5000:])
 fresh={}
 for m in order:
  out=O/Path(*m.split('.')).with_suffix('.olean');family={}
  for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
   p=out.with_suffix(suffix)
   if p.is_file():assert not p.is_symlink();family[str(p)]=sha(p)
  fresh[m]={'source':str(W/rows[m]['source_snapshot']),'source_sha256':rows[m]['source_sha256'],'original_source':rows[m]['source'],
     'physical_object':str(out),'selected_object':str(out),'object_sha256':sha(out),'family':family,
     'credit':('UNCHANGED_MATHLIB_REFERENCE_RECOMPILE'if m.startswith('Mathlib.')else 'EXISTING_PROJECT_SOURCE_VERBATIM_RECOMPILE_NO_NEW_PROOF_CREDIT')}
 save('fresh-source-object-pairs-before-audit.json',fresh)
 argv=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=20000000','--stdin'];log=E/'logs/native-all-owned.log';start=time.monotonic()
 with log.open('wb')as f:r=subprocess.run(argv,cwd=W,env=env,input=reader.read_bytes(),stdout=f,stderr=subprocess.STDOUT,timeout=600)
 save('native-audit-run.json',{'argv':argv,'exit_code':r.returncode,'seconds':time.monotonic()-start,'source_sha256':sha(reader),'log_sha256':sha(log)})
 text=log.read_text();assert r.returncode==0 and not re.search(r'\berror:|sorryAx|declaration uses .sorry.',text),text[-10000:]
 actual={};decl=[];duplicates=[];counts={}
 for line in text.splitlines():
  if line.startswith('LOAD\t'):
   _,m,p=line.split('\t');assert m not in actual;actual[m]=p
  elif line.startswith('DECL\t'):
   _,m,n,internal,private,axs=line.split('\t');decl.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
  elif line.startswith('MODULECOUNT\t'):
   _,m,n=line.split('\t');counts[m]=int(n)
  elif line.startswith('DUPLICATE\t'):duplicates.append(line)
 assert set(actual)==set(allpairs),('actual loader changed',set(actual)-set(allpairs),set(allpairs)-set(actual))
 assert set(counts)==set(order) and all(counts[m]==sum(d['module']==m for d in decl)for m in order)
 for m,r in old.items():assert actual[m]==r['selected_object'] and sha(actual[m])==r['object_sha256']
 for m,r in fresh.items():
  assert actual[m]==r['physical_object']
  for p,h in r['family'].items():assert sha(p)==h
 for dest,p in aliases.items():assert str(Path(dest).resolve(strict=True))==p
 after={p:sha(p)for p in controls};save('hashes-after.json',after);assert after==controls
 for n,x in [('actual-loader.json',actual),('all-owned.json',decl),('duplicate-instances.json',duplicates),('fresh-source-object-pairs.json',fresh),('actual-source-object-pairs.json',old|fresh),('per-module-owned-counts.json',counts)]:save(n,x)
 ref=sum(m.startswith('Mathlib.')for m in order);v={'status':'FRESH35_JOINT_REFERENCE_VERSION_CLOSURE_STRICT_STD3_PASS','at':datetime.now(timezone.utc).isoformat(),
 'fresh_sources':len(order),'reference_sources':ref,'existing_project_sources':len(order)-ref,'all_owned_instances':len(decl),'unique_owned_names':len({d['name']for d in decl}),'private_instances':sum(d['private']for d in decl),'internal_instances':sum(d['internal']for d in decl),
 'reference_owned_instances':sum(n for m,n in counts.items()if m.startswith('Mathlib.')),'per_module':counts,'strict_flags_and_std3':True,'duplicates_fullinfo_raw_type_value_equal':True,'duplicate_instances':len(duplicates),
 'actual_loader':len(actual),'old_modules':len(old),'old_family_files':len(native),'controlled_hashes':len(controls),'all_before_after_fixed':True,'unpaired_inputs':0,
 'source_warning_count':sum(len(r['warning_headers'])for r in runs),'raw_source_logs_all_preserved':True,'new_mathematical_proofs_authored_here':False,
 'combined_consumer_theorem_proved':False,'root_acceptance_claimed':False,'historical_reference277_strict_FAIL_preserved':True}
 save('verification.json',v);print(json.dumps(v,indent=2),flush=True)
except BaseException as error:
 save('FAILURE.json',{'status':'FAILED_RETAINED_NO_EXPANSION','exception':repr(error),'traceback':traceback.format_exc()})
 raise
