"""Independent new p3 initial/stage target5 check; exact read-only old pairs."""
from pathlib import Path
import json,hashlib,os,re,subprocess,time,datetime
W=Path(__file__).resolve().parent
A=W.parent/'three_handle_initial_and_stages'
GP=W.parent/'three_handle_geometry_compression_peer'
MODS=['ThreeHandleCollarRegions','ThreeHandleInitialPatch','ThreeHandleSeamGoodPosition','ThreeHandleTwoStageExtension','ThreeHandleNormalizedExtension']
SOURCES={m:A/(m+'.lean') for m in MODS}
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
locks={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);x=sha(p)
 assert h is None or x==h,(str(p),x,h)
 assert str(p) not in locks or locks[str(p)]==x
 locks[str(p)]=x
 return x
def freeze(d,n):
 f=d/n;pin(f);v=read(f)
 for p,r in v['files'].items():
  q=Path(p);pin(q if q.is_absolute() else d/q,r['sha256'] if isinstance(r,dict) else r)
 return len(v['files'])
assert sha(A/'FINAL_FREEZE.json')=='0cabfb8aa50a031347af8843f6a9f2320a78fb9e96aad2de14addcfa25c6df6b'
assert sha(A/'verification.json')=='b85a77324c7b90191f8f8d645379021920136672597a657d25ef7a8102243a5b'
fc={str(A):freeze(A,'FINAL_FREEZE.json'),str(GP):freeze(GP,'FINAL_REVIEW_FREEZE.json')}
av=read(A/'evidence/verification.json');pv=read(GP/'evidence/verification.json')
assert av['status']=='AUTHOR_FRESH5_ALL_OWNED_PASS_PENDING_PEER' and av['all_owned']==80
assert pv['pass'] and pv['all_owned_count']==109 and not pv['reviewer_authored_targets']
sf=read(A/'SOURCE_FREEZE.json');assert sf['source_order']==MODS
for m,p in SOURCES.items():pin(p,sf['sources'][str(p)])
oldbank=read(A/'evidence/inherited-source-object-pairs.json')
EV=W/'evidence';EV.mkdir(exist_ok=False);OBJ=EV/'objects';OBJ.mkdir();assert not list(OBJ.iterdir())
cfg=read(A/'evidence/environment.json');native=str(Path(cfg['tool']).parents[1]/'lib/lean')
paths=[p for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(A) and p!=native]
paths=[p.replace(str(W.parent/'three_handle_geometry/evidence/objects'),str(GP/'evidence/objects')) for p in paths]
paths=[native,*paths]
assert all(Path(p).is_dir() and all(not (Path(p)/(m+'.olean')).exists() for m in MODS) for p in paths)
assert str(W.parent/'three_handle_geometry/evidence/objects') not in paths
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='NONAUTHOR fresh actual p3 initial5, exact old main pairs plus independent geometry peer',target_fallback=False,own_prefix_initially_empty=True)
(EV/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
env={k:v for k,v in os.environ.items() if k in ['PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ']};env['LEAN_PATH']=cfg['LEAN_PATH']
TOOL=cfg['tool'];pin(TOOL);runs=[]
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2)+'\n')
def run(n,src,out=None):
 argv=[TOOL,'-DautoImplicit=false','-DmaxHeartbeats=4000000']
 argv+=['--root='+str(A),str(src),'-o',str(out)] if out else ['--stdin']
 t=time.monotonic();r=subprocess.run(argv,cwd=W,env=env,input=None if out else src.read_text(),capture_output=True,text=True,timeout=300)
 s=r.stdout+r.stderr;(EV/(n+'.log')).write_text(s)
 runs.append(dict(label=n,argv=argv,exit_code=r.returncode,seconds=time.monotonic()-t,input_sha256=sha(src),log_sha256=sha(EV/(n+'.log')),output_bytes=len(s.encode()),object_sha256=sha(out) if out and out.exists() else None));save('runs.json',runs)
 print(n,r.returncode,len(s.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',s),s[-10000:]
 if out:assert not s
 return s
def loader(s):return dict(l.split('\t',2)[1:] for l in s.splitlines() if l.startswith('LOAD\t'))
imports=list(dict.fromkeys(m for p in SOURCES.values() for m in re.findall(r'^import (\S+)',p.read_text(),re.M) if m not in MODS))
priorinput=EV/'PriorLoader.input';priorinput.write_text(''.join('import '+m+'\n' for m in imports)+'''import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
prior=loader(run('prior-loader',priorinput));assert set(prior)==set(oldbank)
assert not any(m in prior for m in MODS)
assert 'LashofHandleContract' in prior and not any(m.endswith('.LashofHandleContract') for m in prior)
for m in ['TwoHandleGeometry','TwoHandleCollarDisplacement','TwoHandleCollarRegions','TwoHandleInitialPatch','TwoHandleSeamGoodPosition','TwoHandleTwoStageExtension','TwoHandleNormalizedExtension','SampleHandleNormalizedExtension','FiniteGridHandleAssembly']:assert m not in prior
pairs={}
for m,p in prior.items():
 r=oldbank[m];pin(r['source'],r['source_sha256']);pin(p,r['object_sha256'])
 if m in ['ThreeHandleGeometry','ThreeHandleCollarDisplacement']:
  assert p==str(GP/'evidence/objects'/(m+'.olean'))
  assert sha(r['source'])==pv['sources'][m]['sha256']
  role='EXACT_FROZEN_NONAUTHOR_GEOMETRY_PEER'
 else:
  assert Path(p).resolve()==Path(r['physical_object']).resolve(),m
  role=r['source_role']
 pairs[m]=dict(r,selected_object=p,physical_object=str(Path(p).resolve()),independent_role=role,prior_selected_object=r['selected_object'],same_main_object_bytes_as_author=True)
save('inherited-source-object-pairs.json',pairs)
owned=EV/'AllOwned.input';owned.write_text(''.join('import '+m+'\n' for m in MODS)+'''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`ThreeHandleCollarRegions,`ThreeHandleInitialPatch,`ThreeHandleSeamGoodPosition,`ThreeHandleTwoStageExtension,`ThreeHandleNormalizedExtension]
 let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let m := env.header.moduleNames[i.toNat]!
   if targets.contains m then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check @LashofThreeHandleInitialPatch.exists_initial_collar_patch
#check @LashofThreeHandleSeamGoodPosition.exists_extension_of_seam_avoidance
#check @LashofThreeHandleStages.exists_two_stage_handle_extension
#check @LashofThreeHandleNormalizedExtension.exists_normalized_sample_handle_extension
''')
for p in [Path(__file__),A/'SOURCE_FREEZE.json',A/'TARGET.md',A/'PROOF_NOTES.md',EV/'environment.json',priorinput,owned]:pin(p)
save('hashes-before.json',locks)
for m,p in SOURCES.items():
 assert not any(t in p.read_text() for t in ['sorry','admit','axiom '])
 run(m,p,OBJ/(m+'.olean'))
audit=run('all-owned',owned);actual=loader(audit);decls=[]
for l in audit.splitlines():
 if l.startswith('DECL\t'):
  _,m,n,i,p,a=l.split('\t');decls.append(dict(module=m,name=n,internal=i=='true',private=p=='true',axioms=a))
assert len(decls)==80 and set(actual)==set(prior)|set(MODS)
for m in MODS:assert actual[m]==str(OBJ/(m+'.olean'))
for m,p in prior.items():assert actual[m]==p
assert len({d['name'] for d in decls})==len(decls)
assert {p:sha(p) for p in locks}==locks
freeze(A,'FINAL_FREEZE.json');freeze(GP,'FINAL_REVIEW_FREEZE.json')
save('hashes-after.json',{p:sha(p) for p in locks});save('actual-loader.json',actual);save('all-owned.json',decls)
version=subprocess.check_output([TOOL,'--version'],text=True,env=env).strip()
v=dict(status='NONAUTHOR_FRESH5_ALL80_PASS',pass_=True,reviewer_authored_targets=False,reviewer_authored_geometry_initial_p2_and_old_time_prerequisites=True,sources={m:{'source':str(p),'sha256':sha(p),'lines':len(p.read_text().splitlines())} for m,p in SOURCES.items()},source_order=MODS,fresh_whole_sources=5,whole_source_zero_diagnostics=True,all_owned_count=len(decls),owned_by_module={m:sum(d['module']==m for d in decls) for m in MODS},public_count=sum(not d['internal'] and not d['private'] for d in decls),private_count=sum(d['private'] for d in decls),standard_three_axioms_only=True,strict_safety=True,private_generated_included=True,tool_version=version,runs=runs,actual_loader_count=len(actual),old_source_main_object_pairs=len(prior),all_old_source_main_hashes_fixed=True,selected_geometry_from_nonauthor_peer=True,geometry_objects_bytes_same_as_author=True,other_old_paths_exactly_unchanged=True,locked_source_object_control_files=len(locks),frozen_packages_checked=fc,target_fallback=False,own_prefix_initially_empty=True,p2_targets_imported=False,single_flat_contract_identity=True,old_proof_closure_rebuilt=False,all_old_companions_rehashed=False,old_pending_states_upgraded=False,Claude_or_reciprocal_acceptance_claimed=False,full_general_germ_p3_B_S2_Poincare_claimed=False,original_f_h_tau_and_original_all_time=True,Git_commands=False,finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
v['pass']=v.pop('pass_');save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count','owned_by_module','actual_loader_count','locked_source_object_control_files']},indent=2))
