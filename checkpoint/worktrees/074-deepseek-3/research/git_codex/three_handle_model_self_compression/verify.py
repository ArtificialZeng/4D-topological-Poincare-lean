from pathlib import Path
import os,json,hashlib,subprocess,datetime,time
W=Path(__file__).resolve().parent;ROOT=W.parents[2]
SOURCES={m:W/(m+'.lean') for m in ['ThreeHandleModelWindow','ThreeHandleModelSelfCompression']}
GEO=W.parent/'three_handle_geometry';REG=W.parent/'three_handle_initial_and_stages';GP=W.parent/'three_handle_geometry_compression_peer'
OLD=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182');sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def checkfreeze(folder):
 name='FINAL_REVIEW_FREEZE.json' if folder==GP else 'FINAL_FREEZE.json'
 d=json.loads((folder/name).read_text())
 for p,r in d['files'].items():assert sha(Path(p) if Path(p).is_absolute() else folder/p)==(r['sha256'] if isinstance(r,dict) else r),p
 return d
GF=checkfreeze(GEO);RF=checkfreeze(REG)
# Explicitly disclose the actually available state; a peer is used only if it is final.
geo_peer=(GP/'FINAL_REVIEW_FREEZE.json').exists();GDIR=GP if geo_peer else GEO
if geo_peer:PF=checkfreeze(GP)
for m,d in json.loads((W/'SOURCE_FREEZE.json').read_text())['sources'].items():assert sha(d['source'])==d['sha256']
RS=REG/'ThreeHandleCollarRegions.lean';assert sha(RS)=='2bbc2f2f61065eb3be5bce9fcef227572e9569ffc5e7d9886f66f5c637e30f81'
OUT=W/'evidence';OUT.mkdir(exist_ok=False);OBJ=OUT/'objects';OBJ.mkdir()
cfg=json.loads((W/'development/environment.json').read_text());native=str(Path(cfg['tool']).parents[1]/'lib/lean')
paths=[p for p in cfg['LEAN_PATH'].split(':') if not p.startswith(str(W)) and p!=native]
paths=[p.replace(str(REG/'development/objects'),str(REG/'evidence/objects')).replace(str(GEO/'evidence/objects'),str(GDIR/'evidence/objects')) for p in paths]
paths=[native,*paths];assert all(not (Path(p)/(m+'.olean')).exists() for p in paths for m in SOURCES)
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='AUTHOR emptyfresh2 actual p3 model window and onto-collar/expanded self-compression; formal frozen Geometry/Regions prior states explicitly recorded, no acceptance upgrade.')
(OUT/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n');ENV=os.environ.copy();ENV.pop('LEAN_SYSROOT',None);ENV.pop('LEAN_SRC_PATH',None);ENV['LEAN_PATH']=cfg['LEAN_PATH'];TOOL=cfg['tool'];runs=[]
def run(argv,name,body=None):
 start=datetime.datetime.now(datetime.timezone.utc).isoformat();t=time.monotonic();r=subprocess.run(argv,input=body,cwd=W,env=ENV,text=True,capture_output=True,timeout=240);s=r.stdout+r.stderr;(OUT/name).write_text(s)
 runs.append({'argv':argv,'exit_code':r.returncode,'started_utc':start,'seconds':time.monotonic()-t,'log':str(OUT/name),'log_sha256':sha(OUT/name),'output_bytes':len(s.encode())})
 if r.returncode:raise RuntimeError(s[-3000:])
 return s
def loader(s):return dict(l.split('\t',2)[1:] for l in s.splitlines() if l.startswith('LOAD\t'))
pcode='''import ThreeHandleCollarRegions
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
for m in ['ThreeHandleGeometry','ThreeHandleCollarDisplacement']:assert prior[m]==str(GDIR/'evidence/objects'/(m+'.olean'))
assert prior['ThreeHandleCollarRegions']==str(REG/'evidence/objects/ThreeHandleCollarRegions.olean')
for m in ['TwoHandleGeometry','TwoHandleCollarRegions','TwoHandleModelWindow','TwoHandleModelSelfCompression','SampleCollarRegions','ModelWindowSelfCompression','NormalizedHandleExtension','FiniteGridHandleAssembly']:assert m not in prior
bankpath=W.parent/'two_handle_model_self_compression/evidence/old-object-lock.json';bank=json.loads(bankpath.read_text());old={};formal_new_prior=[]
for m,p in prior.items():
 h=sha(p)
 if m in ['ThreeHandleGeometry','ThreeHandleCollarDisplacement','ThreeHandleCollarRegions']:
  kind='frozen formal p3 prerequisite; root peer' if (geo_peer and m!='ThreeHandleCollarRegions') else 'frozen formal p3 AUTHOR prerequisite pending peer';formal_new_prior.append(m)
 else:assert m in bank and h==bank[m]['sha256_before'],m;kind='exact unchanged old main-object bank'
 old[m]={'selected_object':p,'physical_object':str(Path(p).resolve()),'sha256_before':h,'role':kind}
(OUT/'old-object-lock.json').write_text(json.dumps(old,indent=2)+'\n')
direct={
'LashofHandleContract':OLD/'research/terminal_codex_wave_20261018/proper_flow_review/resume-003/LashofHandleContract.lean',
'ThreeHandleGeometry':GEO/'ThreeHandleGeometry.lean','ThreeHandleCollarDisplacement':GEO/'ThreeHandleCollarDisplacement.lean','ThreeHandleCollarRegions':RS,
'DifferentialGeometry.Topology.ClosedBall.RadialCompression':OLD/'stable435/differential-geometry/DifferentialGeometry/Topology/ClosedBall/RadialCompression.lean'}
provenance={m:{'source':str(p),'source_sha256':sha(p),'selected_object':prior[m],'object_sha256':sha(prior[m]),'role':old[m]['role']} for m,p in direct.items()}
(OUT/'direct-source-object-provenance.json').write_text(json.dumps(provenance,indent=2)+'\n')
tracked={str(p):sha(p) for p in [*SOURCES.values(),W/'SOURCE_FREEZE.json',W/'TARGET.md',W/'verify.py',OUT/'environment.json',GEO/'FINAL_FREEZE.json',GEO/'evidence/verification.json',REG/'FINAL_FREEZE.json',REG/'evidence/verification.json',*direct.values(),bankpath,Path(TOOL)]}
if geo_peer:
 tracked[str(GP/'FINAL_REVIEW_FREEZE.json')]=sha(GP/'FINAL_REVIEW_FREEZE.json')
 tracked[str(GP/'evidence/verification.json')]=sha(GP/'evidence/verification.json')
(OUT/'hashes-before.json').write_text(json.dumps(tracked,indent=2)+'\n')
for m,p in SOURCES.items():
 assert all(t not in p.read_text() for t in ['sorry','admit','axiom '])
 s=run([TOOL,'-DautoImplicit=false','-DmaxHeartbeats=3000000','--root='+str(W),str(p),'-o',str(OBJ/(m+'.olean'))],m+'.log');assert s==''
audit='''import ThreeHandleModelWindow
import ThreeHandleModelSelfCompression
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`ThreeHandleModelWindow, `ThreeHandleModelSelfCompression]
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
#check LashofThreeHandleModelWindow.closure_D₂_subset_W₀
#check LashofThreeHandleModelWindow.closure_W₀_subset_collar
#check LashofThreeHandleModelSelfCompression.exists_model_window_self_compression
'''
(OUT/'AllOwned.lean').write_text(audit);s=run([TOOL,'--stdin'],'all-owned.log',audit);final=loader(s);rows=[l.split('\t')[1:] for l in s.splitlines() if l.startswith('DECL\t')]
assert set(final)==set(prior)|set(SOURCES)
for m in SOURCES:assert final[m]==str(OBJ/(m+'.olean'))
for m,r in old.items():
 assert final[m]==r['selected_object'];r['sha256_after']=sha(r['physical_object']);assert r['sha256_after']==r['sha256_before'],m
for p,h in tracked.items():assert sha(p)==h,p
checkfreeze(GEO);checkfreeze(REG)
if geo_peer:checkfreeze(GP)
(OUT/'old-object-lock.json').write_text(json.dumps(old,indent=2)+'\n');(OUT/'actual-loader.json').write_text(json.dumps(final,indent=2)+'\n');(OUT/'all-owned.json').write_text(json.dumps(rows,indent=2)+'\n');(OUT/'hashes-after.json').write_text(json.dumps({p:sha(p) for p in tracked},indent=2)+'\n')
v={'status':'AUTHOR_FRESH2_ALL_OWNED_PASS_PENDING_PEER','pass':True,'source_order':list(SOURCES),'sources':{m:{'source':str(p),'sha256':sha(p),'lines':len(p.read_text().splitlines())} for m,p in SOURCES.items()},'fresh_whole_sources':2,'whole_source_zero_diagnostics':True,'all_owned_count':len(rows),'per_module':{m:sum(r[0]==m for r in rows) for m in SOURCES},'public_count':sum(r[2]=='false' and r[3]=='false' for r in rows),'private_count':sum(r[3]=='true' for r in rows),'all_private_generated_included':True,'standard_three_axioms_only':True,'strict_safety':True,'tool_version':subprocess.check_output([TOOL,'--version'],text=True).strip(),'runs':runs,'actual_loader_count':len(final),'all_old_selected_main_objects_fixed':len(prior),'new_formal_p3_prior_modules':formal_new_prior,'remaining_old_modules_matching_frozen_bank':len(prior)-len(formal_new_prior),'all_source_control_hashes_fixed':True,'new_target_fresh_loaders_exact':True,'new_object_sha256':{m:sha(OBJ/(m+'.olean')) for m in SOURCES},'geometry_from_nonauthor_peer':geo_peer,'geometry_author_final_verified':True,'regions_author_final_verified':True,'regions_root_peer_acceptance_claimed':False,'opposite_engineer_or_Claude_acceptance_claimed':False,'frozen_geometry_artifacts_checked':len(GF['files']),'frozen_regions_package_artifacts_checked':len(RF['files']),'old_closure_rebuilt':False,'old_companions_all_rehashed':False,'single_flat_contract_identity':True,'no_p2_module_import':True,'true_Side3_and_Free1_inverse_and_zero_continuity':True,'core_expanded_collar_all_exact_image_equalities':True,'whole_attaching_pointwise_fixed':True,'both_model_window_closures_into_arbitrary_original_D_B':True,'desired_d_or_onto_certificate_input':False,'full_p3_B_S2_Poincare_claimed':False,'Git_commands':False,'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(OUT/'verification.json').write_text(json.dumps(v,indent=2)+'\n');print(json.dumps({k:v[k] for k in ['status','all_owned_count','per_module','public_count','private_count','actual_loader_count','remaining_old_modules_matching_frozen_bank','geometry_from_nonauthor_peer']},indent=2))
