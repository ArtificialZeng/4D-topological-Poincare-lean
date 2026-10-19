from pathlib import Path
import os,json,hashlib,subprocess,datetime,time
W=Path(__file__).resolve().parent;ROOT=W.parents[2];WINDOW=W.parent/'two_handle_model_window'
SOURCES={'TwoHandleModelWindow':WINDOW/'TwoHandleModelWindow.lean','TwoHandleModelSelfCompression':W/'TwoHandleModelSelfCompression.lean'}
PEERS=[W.parent/'two_handle_geometry_peer',W.parent/'two_handle_initial_patch_peer']
OLD=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182');sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def freezecheck(folder):
 d=json.loads((folder/'FINAL_FREEZE.json').read_text())
 for p,r in d['files'].items():assert sha(Path(p) if Path(p).is_absolute() else folder/p)==(r['sha256'] if isinstance(r,dict) else r),p
 return d
PF={str(p):freezecheck(p) for p in PEERS}
for m,p in SOURCES.items():assert sha(p)==json.loads((p.parent/'SOURCE_FREEZE.json').read_text())['sha256']
OUT=W/'evidence';OUT.mkdir(exist_ok=False);OBJ=OUT/'objects';OBJ.mkdir()
cfg=json.loads((W/'development/environment.json').read_text());native=str(Path(cfg['tool']).parents[1]/'lib/lean')
paths=[native]+[p for p in cfg['LEAN_PATH'].split(':') if p!=native and not p.startswith(str(W)) and not p.startswith(str(WINDOW))]
assert all(not (Path(p)/(m+'.olean')).exists() for p in paths for m in SOURCES)
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='AUTHOR joint fresh2 all-owned physical p2 fixed window and global supported radial self-compression; root geometry/initial peer caches reused; no fullp2/B/S2.')
(OUT/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n');ENV=os.environ.copy();ENV.pop('LEAN_SYSROOT',None);ENV.pop('LEAN_SRC_PATH',None);ENV['LEAN_PATH']=cfg['LEAN_PATH'];TOOL=cfg['tool'];runs=[]
def run(argv,name,body=None):
 start=datetime.datetime.now(datetime.timezone.utc).isoformat();t=time.monotonic();r=subprocess.run(argv,input=body,cwd=W,env=ENV,text=True,capture_output=True,timeout=240);s=r.stdout+r.stderr;(OUT/name).write_text(s)
 runs.append({'argv':argv,'exit_code':r.returncode,'started_utc':start,'seconds':time.monotonic()-t,'log':str(OUT/name),'log_sha256':sha(OUT/name),'output_bytes':len(s.encode())})
 if r.returncode:raise RuntimeError(s[-3000:])
 return s
def loader(s):return dict(l.split('\t',2)[1:] for l in s.splitlines() if l.startswith('LOAD\t'))
pcode='''import TwoHandleCollarRegions
import DifferentialGeometry.Topology.ClosedBall.RadialCompression
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
(OUT/'PriorLoader.lean').write_text(pcode);prior=loader(run([TOOL,'--stdin'],'prior-loader.log',pcode));assert not any(m in prior for m in SOURCES)
assert all(m=='LashofHandleContract' or not m.endswith('.LashofHandleContract') for m in prior)
for m in ['TwoHandleGeometry','TwoHandleCollarDisplacement']:assert prior[m]==str(PEERS[0]/'evidence/objects'/(m+'.olean'))
assert prior['TwoHandleCollarRegions']==str(PEERS[1]/'evidence/objects/TwoHandleCollarRegions.olean')
for m in ['SampleCollarRegions','CompactModelWindow','ModelWindowSelfCompression','NormalizedHandleExtension','FiniteGridHandleAssembly','OriginalCubicalHandleBinding']:assert m not in prior
bankpaths=[W.parent/'two_handle_stages_peer/evidence/old-object-lock.json',W.parent/'two_handle_compression_peer/evidence/old-object-lock.json']
banks=[json.loads(p.read_text()) for p in bankpaths]
old={};bankcounts={str(p):0 for p in bankpaths}
for m,p in prior.items():
 h=sha(p);matching=[i for i,b in enumerate(banks) if m in b and b[m]['sha256_before']==h];assert matching,m
 i=matching[0];bankcounts[str(bankpaths[i])]+=1
 old[m]={'selected_object':p,'physical_object':str(Path(p).resolve()),'sha256_before':h,'matches_frozen_prior_bank':str(bankpaths[i])}
(OUT/'old-object-lock.json').write_text(json.dumps(old,indent=2)+'\n')
direct={
'LashofHandleContract':OLD/'research/terminal_codex_wave_20261018/proper_flow_review/resume-003/LashofHandleContract.lean',
'TwoHandleGeometry':W.parent/'two_handle_geometry/TwoHandleGeometry.lean',
'TwoHandleCollarDisplacement':W.parent/'two_handle_geometry/TwoHandleCollarDisplacement.lean',
'TwoHandleCollarRegions':W.parent/'two_handle_initial_patch/TwoHandleCollarRegions.lean',
'DifferentialGeometry.Topology.ClosedBall.RadialCompression':OLD/'stable435/differential-geometry/DifferentialGeometry/Topology/ClosedBall/RadialCompression.lean'}
provenance={m:{'source':str(p),'source_sha256':sha(p),'selected_object':prior[m],'object_sha256':sha(prior[m]),'role':'read-only previously reviewed source/cache, not rebuilt'} for m,p in direct.items()}
for label,p in [('p1_model_window_template_no_import',W.parent/'parameter_local_germ/CompactModelWindow.lean'),('p1_selfcompression_template_no_import',W.parent/'model_window_self_compression/ModelWindowSelfCompression.lean')]:provenance[label]={'source':str(p),'source_sha256':sha(p),'role':'readonly proof adaptation source, no old private declaration imported'}
(OUT/'direct-source-object-provenance.json').write_text(json.dumps(provenance,indent=2)+'\n')
tracked={str(p):sha(p) for p in [*SOURCES.values(),WINDOW/'SOURCE_FREEZE.json',W/'SOURCE_FREEZE.json',WINDOW/'TARGET.md',W/'TARGET.md',W/'verify.py',OUT/'environment.json',*[p/'FINAL_FREEZE.json' for p in PEERS],*[p/'evidence/verification.json' for p in PEERS],*direct.values(),*bankpaths,Path(TOOL)]}
(OUT/'hashes-before.json').write_text(json.dumps(tracked,indent=2)+'\n')
for m,p in SOURCES.items():
 assert all(t not in p.read_text() for t in ['sorry','admit','axiom '])
 s=run([TOOL,'-DautoImplicit=false','-DmaxHeartbeats=3000000','--root='+str(p.parent),str(p),'-o',str(OBJ/(m+'.olean'))],m+'.log');assert s==''
audit='''import TwoHandleModelWindow
import TwoHandleModelSelfCompression
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`TwoHandleModelWindow, `TwoHandleModelSelfCompression]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Unsafe target declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check LashofTwoHandleModelWindow.closure_D₂_subset_W₀
#check LashofTwoHandleModelWindow.closure_W₀_subset_collar
#check LashofTwoHandleModelSelfCompression.exists_model_window_self_compression
'''
(OUT/'AllOwned.lean').write_text(audit);s=run([TOOL,'--stdin'],'all-owned.log',audit);final=loader(s);rows=[l.split('\t')[1:] for l in s.splitlines() if l.startswith('DECL\t')]
assert set(final)==set(prior)|set(SOURCES)
for m in SOURCES:assert final[m]==str(OBJ/(m+'.olean'))
for m,r in old.items():
 assert final[m]==r['selected_object'];r['sha256_after']=sha(r['physical_object']);assert r['sha256_after']==r['sha256_before'],m
for p,h in tracked.items():assert sha(p)==h,p
for p in PEERS:freezecheck(p)
(OUT/'old-object-lock.json').write_text(json.dumps(old,indent=2)+'\n');(OUT/'actual-loader.json').write_text(json.dumps(final,indent=2)+'\n');(OUT/'all-owned.json').write_text(json.dumps(rows,indent=2)+'\n');(OUT/'hashes-after.json').write_text(json.dumps({p:sha(p) for p in tracked},indent=2)+'\n')
v={'status':'AUTHOR_JOINT_FRESH2_ALL_OWNED_PASS_PENDING_PEER','pass':True,'source_order':list(SOURCES),'sources':{m:{'source':str(p),'sha256':sha(p),'lines':len(p.read_text().splitlines())} for m,p in SOURCES.items()},'fresh_whole_sources':2,'whole_source_zero_diagnostics':True,'all_owned_count':len(rows),'per_module':{m:sum(r[0]==m for r in rows) for m in SOURCES},'public_count':sum(r[2]=='false' and r[3]=='false' for r in rows),'private_count':sum(r[3]=='true' for r in rows),'all_owned_private_generated_included':True,'standard_three_axioms_only':True,'strict_safety':True,'tool_version':subprocess.check_output([TOOL,'--version'],text=True).strip(),'runs':runs,'actual_loader_count':len(final),'old_main_objects_rehashed_before_after':len(prior),'old_frozen_bank_match_counts':bankcounts,'all_old_and_source_control_hashes_fixed':True,'all_new_targets_exact_fresh_loaders':True,'new_object_sha256':{m:sha(OBJ/(m+'.olean')) for m in SOURCES},'prerequisite_root_peer_freezes_checked':{p:len(f['files']) for p,f in PF.items()},'old_closure_rebuilt':False,'old_companions_all_rehashed':False,'single_flat_contract_identity':True,'old_p1_private_declarations_imported':False,'side_radius_homeomorphism_actual_inverse_zero_continuity_proved':True,'core_expanded_collar_all_image_equalities_proved':True,'attaching_vectors_fixed_pointwise_proved':True,'both_compact_model_windows_sent_to_arbitrary_original_opens':True,'desired_d_or_onto_certificate_input':False,'full_p2_B_S2_Poincare_claimed':False,'git_operations':False,'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(OUT/'verification.json').write_text(json.dumps(v,indent=2)+'\n');print(json.dumps({k:v[k] for k in ['status','all_owned_count','per_module','public_count','private_count','actual_loader_count','old_main_objects_rehashed_before_after','old_frozen_bank_match_counts']},indent=2))
