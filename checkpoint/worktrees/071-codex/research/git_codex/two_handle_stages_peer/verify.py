from pathlib import Path
import os,json,hashlib,subprocess,datetime,time,re
W=Path(__file__).resolve().parent;ROOT=W.parents[2];A=W.parent/'two_handle_stages'
MODS=['TwoHandleSeamGoodPosition','TwoHandleTwoStageExtension','TwoHandleNormalizedExtension'];SOURCES={m:A/(m+'.lean') for m in MODS}
PEERS=[W.parent/'two_handle_geometry_peer',W.parent/'two_handle_initial_patch_peer']
OLD=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def freezecheck(folder):
 d=json.loads((folder/'FINAL_FREEZE.json').read_text())
 for p,r in d['files'].items():assert sha(Path(p) if Path(p).is_absolute() else folder/p)==(r['sha256'] if isinstance(r,dict) else r),p
 return d
AF=freezecheck(A);PF={str(p):freezecheck(p) for p in PEERS}
assert sha(A/'evidence/verification.json')=='32e1d1212b2d1e0908405adb6440d2c1ae4fd657ad3d12a4aba0e0b14e973ea9'
AV=json.loads((A/'evidence/verification.json').read_text());assert AV['status']=='AUTHOR_FRESH3_ALL_OWNED_PASS_PENDING_PEER'
for p,h in AV['sources'].items():assert sha(p)==h,p
OUT=W/'evidence';OUT.mkdir(exist_ok=False);OBJ=OUT/'objects';OBJ.mkdir()
cfg=json.loads((A/'evidence/environment.json').read_text());paths=[p for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(A)]
assert all(not (Path(p)/(m+'.olean')).exists() for p in paths for m in MODS)
cfg.update(cwd=str(A),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='NONAUTHOR independent fresh3/all-owned root p2 stages; reviewer authored initial/geometry/oldtime prerequisites, not these targets. Explicit specialdata only, no fullp2/B/S2.')
(OUT/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
ENV=os.environ.copy();ENV.pop('LEAN_SYSROOT',None);ENV.pop('LEAN_SRC_PATH',None);ENV['LEAN_PATH']=cfg['LEAN_PATH'];TOOL=cfg['tool'];runs=[]
def run(argv,name,body=None):
 t=time.monotonic();start=datetime.datetime.now(datetime.timezone.utc).isoformat();r=subprocess.run(argv,input=body,cwd=A,env=ENV,text=True,capture_output=True,timeout=240);s=r.stdout+r.stderr;(OUT/name).write_text(s)
 runs.append({'argv':argv,'exit_code':r.returncode,'started_utc':start,'seconds':time.monotonic()-t,'log':str(OUT/name),'log_sha256':sha(OUT/name),'output_bytes':len(s.encode())})
 if r.returncode:raise RuntimeError(s[-3000:])
 return s
def loader(s):return dict(l.split('\t',2)[1:] for l in s.splitlines() if l.startswith('LOAD\t'))
imports=list(dict.fromkeys(m for p in SOURCES.values() for m in re.findall(r'^import (\S+)',p.read_text(),re.M) if m not in MODS))
pcode=''.join('import '+m+'\n' for m in imports)+'''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
(OUT/'PriorLoader.lean').write_text(pcode);prior=loader(run([TOOL,'--stdin'],'prior-loader.log',pcode));assert not any(m in prior for m in MODS)
assert all(m=='LashofHandleContract' or not m.endswith('.LashofHandleContract') for m in prior)
for m in ['TwoHandleGeometry','TwoHandleCollarDisplacement']:assert prior[m]==str(PEERS[0]/'evidence/objects'/(m+'.olean'))
for m in ['TwoHandleCollarRegions','TwoHandleInitialPatch']:assert prior[m]==str(PEERS[1]/'evidence/objects'/(m+'.olean'))
for m in ['SampleCollarRegions','InitialCollarPatch','FiniteGridHandleAssembly','OriginalCubicalHandleBinding']:assert m not in prior
bank=json.loads((A/'evidence/old-object-lock.json').read_text());assert set(prior)==set(bank)
old={}
for m,p in prior.items():
 h=sha(p);assert p==bank[m]['selected_object'] and h==bank[m]['sha256_before'],m
 old[m]={'selected_object':p,'physical_object':str(Path(p).resolve()),'sha256_before':h,'author_frozen_bank':bank[m].get('bank'),'matches_frozen_author_prior_identity':True}
(OUT/'old-object-lock.json').write_text(json.dumps(old,indent=2)+'\n')
direct={
 'LashofHandleContract':OLD/'research/terminal_codex_wave_20261018/proper_flow_review/resume-003/LashofHandleContract.lean',
 'TwoHandleGeometry':W.parent/'two_handle_geometry/TwoHandleGeometry.lean',
 'TwoHandleCollarDisplacement':W.parent/'two_handle_geometry/TwoHandleCollarDisplacement.lean',
 'TwoHandleCollarRegions':W.parent/'two_handle_initial_patch/TwoHandleCollarRegions.lean',
 'TwoHandleInitialPatch':W.parent/'two_handle_initial_patch/TwoHandleInitialPatch.lean',
 'GoodPositionGluing':OLD/'research/parallel_codex/lashof_good_position_gluing/GoodPositionGluing.lean',
 'ParameterBaseChange':OLD/'research/parallel_codex/regular_family_time_pasting/ParameterBaseChange.lean',
 'RegularFamilyTimePasting':OLD/'research/parallel_codex/regular_family_time_pasting/RegularFamilyTimePasting.lean',
 'CubeExtension':OLD/'research/parallel_codex/lashof_cube_extension/CubeExtension.lean'}
prov={m:{'source':str(p),'source_sha256':sha(p),'selected_object':prior[m],'object_sha256':sha(prior[m]),'role':'prior readonly source/object, not rebuilt; author role disclosed in review'} for m,p in direct.items()}
(OUT/'direct-source-object-provenance.json').write_text(json.dumps(prov,indent=2)+'\n')
tracked={str(p):sha(p) for p in [*SOURCES.values(),W/'SEMANTIC_REVIEW.md',W/'verify.py',OUT/'environment.json',A/'FINAL_FREEZE.json',A/'TARGET.md',A/'REPORT.md',A/'evidence/verification.json',*[p/'FINAL_FREEZE.json' for p in PEERS],*[p/'REPORT.md' for p in PEERS],*[p/'evidence/verification.json' for p in PEERS],*direct.values(),Path(TOOL)]}
(OUT/'hashes-before.json').write_text(json.dumps(tracked,indent=2)+'\n')
for m,p in SOURCES.items():
 assert all(s not in p.read_text() for s in ['sorry','admit','axiom '])
 s=run([TOOL,'-DautoImplicit=false','-DmaxHeartbeats=3000000','--root='+str(A),str(p),'-o',str(OBJ/(m+'.olean'))],m+'.log');assert s==''
audit=''.join('import '+m+'\n' for m in MODS)+'''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`TwoHandleSeamGoodPosition, `TwoHandleTwoStageExtension, `TwoHandleNormalizedExtension]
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
#check LashofTwoHandleSeamGoodPosition.exists_extension_of_seam_avoidance
#check LashofTwoHandleStages.exists_two_stage_handle_extension
#check LashofTwoHandleNormalizedExtension.exists_normalized_sample_handle_extension
'''
(OUT/'AllOwned.lean').write_text(audit);s=run([TOOL,'--stdin'],'all-owned.log',audit);final=loader(s);rows=[l.split('\t')[1:] for l in s.splitlines() if l.startswith('DECL\t')]
assert set(final)==set(prior)|set(MODS);assert len(rows)==42
for m in MODS:assert final[m]==str(OBJ/(m+'.olean'))
for m,r in old.items():
 assert final[m]==r['selected_object'];r['sha256_after']=sha(r['physical_object']);assert r['sha256_before']==r['sha256_after'],m
for p,h in tracked.items():assert sha(p)==h,p
freezecheck(A)
for p in PEERS:freezecheck(p)
(OUT/'old-object-lock.json').write_text(json.dumps(old,indent=2)+'\n');(OUT/'actual-loader.json').write_text(json.dumps(final,indent=2)+'\n');(OUT/'all-owned.json').write_text(json.dumps(rows,indent=2)+'\n');(OUT/'hashes-after.json').write_text(json.dumps({p:sha(p) for p in tracked},indent=2)+'\n')
v={'status':'NONAUTHOR_INDEPENDENT_FRESH3_ALL42_PASS','pass':True,'mathematical_author':'root','reviewer_authored_targets':False,'reviewer_authored_prerequisites':['TwoHandleGeometry2','TwoHandleInitialPatch2','old ParameterBaseChange/ClosedCoverLocalHomeomorph/RegularFamilyTimePasting3'],'opposite_engineer_or_Claude_acceptance':False,'sources':{m:{'path':str(p),'sha256':sha(p),'whole_lines_read':len(p.read_text().splitlines())} for m,p in SOURCES.items()},'source_order':MODS,'fresh_whole_sources':3,'whole_sources_zero_diagnostics':True,'all_owned_count':len(rows),'per_module':{m:sum(r[0]==m for r in rows) for m in MODS},'public_count':sum(r[2]=='false' and r[3]=='false' for r in rows),'private_count':sum(r[3]=='true' for r in rows),'all_private_generated_included':True,'standard_three_axioms_only':True,'strict_safety':True,'tool_version':subprocess.check_output([TOOL,'--version'],text=True).strip(),'runs':runs,'actual_loader_count':len(final),'old_main_objects_rehashed_before_after':len(prior),'all_old_exact_frozen_author_identity':True,'all_three_target_loaders_exact_fresh':True,'new_object_sha256':{m:sha(OBJ/(m+'.olean')) for m in MODS},'author_final_freeze_sha256':sha(A/'FINAL_FREEZE.json'),'author_frozen_files_checked':len(AF['files']),'prerequisite_peer_frozen_files_checked':{p:len(f['files']) for p,f in PF.items()},'source_and_controls_fixed':True,'old_closure_rebuilt':False,'old_companion_tree_rehashed':False,'actual_seam_closed_bad_projection_and_open_cover':True,'actual_full_C_produces_R_not_premise':True,'same_original_h_common_N_both_stages':True,'whole_front_join_total_regularity':True,'epsilon_eq_one_and_affine_cancellation_checked':True,'explicit_specialdata_retained':True,'arbitrary_germ_full_p2_B_S2_Poincare_claimed':False,'git_operations':False,'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(OUT/'verification.json').write_text(json.dumps(v,indent=2)+'\n');print(json.dumps({k:v[k] for k in ['status','sources','all_owned_count','per_module','public_count','private_count','actual_loader_count','old_main_objects_rehashed_before_after']},indent=2))
