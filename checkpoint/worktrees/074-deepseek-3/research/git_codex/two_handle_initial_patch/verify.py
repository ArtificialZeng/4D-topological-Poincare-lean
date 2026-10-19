from pathlib import Path
import os,json,hashlib,subprocess,datetime
W=Path(__file__).resolve().parent;ROOT=W.parents[2]
OLD=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
GEO=ROOT/'research/git_codex/two_handle_geometry'
J=OLD/'research/parallel_codex/lashof_initial_collar_extension/independent-review'
OPS=OLD/'research/terminal_codex_wave_20261018/periodic_lift/resume-016'
MODS=['TwoHandleCollarRegions','TwoHandleInitialPatch']
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def checkfreeze(folder,name):
 d=json.loads((folder/name).read_text())
 for p,h in d['files'].items():assert sha(Path(p) if Path(p).is_absolute() else folder/p)==h,p
 for p,h in d.get('fresh_compiler_artifacts',{}).items():assert sha(Path(p) if Path(p).is_absolute() else OLD/p)==h,p
 return d
receipt=json.loads((J/'root-acceptance.json').read_text());assert receipt['status']=='ROOT_ACCEPTED'
for key,f in [('verification_sha256','verification.json'),('report_sha256','REPORT.md'),('final_freeze_sha256','FINAL_REVIEW_FREEZE.json')]:assert sha(J/f)==receipt[key]
jfreeze=checkfreeze(J,'FINAL_REVIEW_FREEZE.json');gfreeze=checkfreeze(GEO,'FINAL_FREEZE.json')
opsreceipt=json.loads((OPS/'root-acceptance.json').read_text());assert opsreceipt['status']=='ROOT_ACCEPTED'
for key,f in [('verification_sha256','verification.json'),('report_sha256','REPORT.md'),('final_freeze_sha256','FINAL_REVIEW_FREEZE.json')]:assert sha(OPS/f)==opsreceipt[key]
opsfreeze=json.loads((OPS/'FINAL_REVIEW_FREEZE.json').read_text())
for p,h in opsfreeze['artifacts'].items():assert sha(OLD/p)==h,p
gv=json.loads((GEO/'evidence/verification.json').read_text());assert gv['pass']
sf=json.loads((W/'SOURCE_FREEZE.json').read_text())
for m,d in sf['sources'].items():assert sha(d['source'])==d['sha256'],m
OUT=W/'evidence';OUT.mkdir(exist_ok=False);OBJ=OUT/'objects';OBJ.mkdir()
cfg=json.loads((W/'development/environment.json').read_text())
native_lean=str(Path(cfg['tool']).parents[1]/'lib/lean')
paths=[native_lean]+[p for p in cfg['LEAN_PATH'].split(':') if not p.startswith(str(W/'development')) and p!=native_lean]
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='AUTHOR fresh2/all-owned actual p2 initial collar patch; J2 ROOT_ACCEPTED peer reused, q2 frozen author cache reused pending peer; no fullp2/B/S2 claim.')
(OUT/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
ENV=os.environ.copy();ENV['LEAN_PATH']=cfg['LEAN_PATH'];ENV.pop('LEAN_SYSROOT',None);TOOL=cfg['tool']
def run(argv,log,body=None):
 start=datetime.datetime.now(datetime.timezone.utc).isoformat();r=subprocess.run(argv,cwd=W,env=ENV,text=True,input=body,capture_output=True,timeout=240)
 (OUT/log).write_text(r.stdout+r.stderr)
 if r.returncode:raise RuntimeError(f'{log}: {r.returncode}: {(r.stdout+r.stderr)[-3000:]}')
 return r,{'argv':argv,'exit_code':r.returncode,'started_utc':start,'log':str(OUT/log),'output_bytes':len((r.stdout+r.stderr).encode())}
def loader(s):return dict(l.split('\t',2)[1:] for l in s.splitlines() if l.startswith('LOAD\t'))
pcode='''import TwoHandleCollarDisplacement
import InitialCollarExtension
import RegularFamilyOperations
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
(OUT/'PriorLoader.lean').write_text(pcode)
p,prun=run([TOOL,'--stdin'],'prior-loader.log',pcode);prior=loader(p.stdout)
assert all(m not in prior for m in MODS)
assert not any(m in prior for m in ['SampleCollarRegions','InitialCollarPatch','NormalizedHandleExtension','FiniteGridHandleAssembly'])
assert all(m=='LashofHandleContract' or not m.endswith('.LashofHandleContract') for m in prior)
for m in ['InitialTimeRescale','InitialCollarExtension']:assert Path(prior[m]).resolve()==(J/'evidence/objects'/(m+'.olean')).resolve(),m
for m in ['TwoHandleGeometry','TwoHandleCollarDisplacement']:assert Path(prior[m]).resolve()==(GEO/'evidence/objects'/(m+'.olean')).resolve(),m
jp=json.loads((J/'evidence/actual-loader.json').read_text());gp=json.loads((GEO/'evidence/old-object-lock.json').read_text())
old={};counts={'accepted_J_peer_cache':0,'frozen_p2_geometry_cache':0,'accepted_RegularFamilyOperations_peer_cache':0,'additional_selected_cache':0}
for m,p in prior.items():
 h=sha(p)
 if m in jp and h==jp[m]['sha256']:bank='accepted_J_peer_cache'
 elif m in gp and h==gp[m]['sha256_before']:bank='frozen_p2_geometry_cache'
 elif m=='RegularFamilyOperations' and Path(p).resolve()==(OPS/'objects/RegularFamilyOperations.olean').resolve():bank='accepted_RegularFamilyOperations_peer_cache'
 elif m in ['TwoHandleGeometry','TwoHandleCollarDisplacement'] and h==sha(GEO/'evidence/objects'/(m+'.olean')):bank='frozen_p2_geometry_cache'
 else:bank='additional_selected_cache'
 counts[bank]+=1
 old[m]={'selected_object':p,'physical_object':str(Path(p).resolve()),'sha256_before':h,'provenance_bank':bank}
(OUT/'old-object-lock.json').write_text(json.dumps(old,indent=2)+'\n')
sourcepaths={
'LashofHandleContract':OLD/'research/terminal_codex_wave_20261018/proper_flow_review/resume-003/LashofHandleContract.lean',
'InitialCollarExtension':OLD/'research/parallel_codex/lashof_initial_collar_extension/InitialCollarExtension.lean',
'InitialTimeRescale':OLD/'research/parallel_codex/lashof_initial_collar_extension/InitialTimeRescale.lean',
'TwoHandleGeometry':GEO/'TwoHandleGeometry.lean','TwoHandleCollarDisplacement':GEO/'TwoHandleCollarDisplacement.lean',
'RegularFamilyOperations':OLD/'research/parallel_codex/lashof_good_position_gluing/RegularFamilyOperations.lean',
'private_proof_adaptation_only_SampleCollarRegions':ROOT/'research/parallel_codex/lashof_initial_collar_patch/SampleCollarRegions.lean',
'private_proof_adaptation_only_InitialCollarPatch':ROOT/'research/parallel_codex/lashof_initial_collar_patch/InitialCollarPatch.lean'}
direct={m:{'source':str(p),'source_sha256':sha(p),'selected_object':prior.get(m),'object_sha256':sha(prior[m]) if m in prior else None,'role':'read-only prior import' if m in prior else 'read-only proof-adaptation provenance, NOT imported'} for m,p in sourcepaths.items()}
(OUT/'direct-source-object-provenance.json').write_text(json.dumps(direct,indent=2)+'\n')
tracked={str(p):sha(p) for p in [*(W/(m+'.lean') for m in MODS),W/'verify.py',W/'TARGET.md',W/'SOURCE_FREEZE.json',OUT/'environment.json',J/'root-acceptance.json',J/'FINAL_REVIEW_FREEZE.json',J/'verification.json',J/'REPORT.md',GEO/'FINAL_FREEZE.json',GEO/'evidence/verification.json',OPS/'root-acceptance.json',OPS/'FINAL_REVIEW_FREEZE.json',*sourcepaths.values()]}
(OUT/'hashes-before.json').write_text(json.dumps(tracked,indent=2)+'\n')
runs=[]
for m in MODS:
 p=W/(m+'.lean');assert all(x not in p.read_text() for x in ['sorry','admit','axiom '])
 r,rr=run([TOOL,'-DmaxHeartbeats=2000000','--root='+str(W),str(p),'-o',str(OBJ/(m+'.olean'))],m+'.log')
 assert r.stdout+r.stderr=='',m+' diagnostics';runs.append(rr)
audit=''.join('import '+m+'\n' for m in MODS)+'''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`TwoHandleCollarRegions, `TwoHandleInitialPatch]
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
#check LashofTwoHandleInitialPatch.exists_initial_collar_patch
'''
(OUT/'AllOwned.lean').write_text(audit)
p,arun=run([TOOL,'--stdin'],'all-owned.log',audit);final=loader(p.stdout)
rows=[l.split('\t')[1:] for l in p.stdout.splitlines() if l.startswith('DECL\t')]
assert set(final)==set(prior)|set(MODS)
for m in MODS:assert final[m]==str(OBJ/(m+'.olean'))
for m,row in old.items():
 assert final[m]==row['selected_object'],m
 row['sha256_after']=sha(row['physical_object']);assert row['sha256_after']==row['sha256_before'],m
(OUT/'old-object-lock.json').write_text(json.dumps(old,indent=2)+'\n')
for p,h in tracked.items():assert sha(p)==h,p
checkfreeze(J,'FINAL_REVIEW_FREEZE.json');checkfreeze(GEO,'FINAL_FREEZE.json')
(OUT/'actual-loader.json').write_text(json.dumps(final,indent=2)+'\n');(OUT/'all-owned.json').write_text(json.dumps(rows,indent=2)+'\n');(OUT/'hashes-after.json').write_text(json.dumps({p:sha(p) for p in tracked},indent=2)+'\n')
v={'status':'AUTHOR_FRESH2_ALL_OWNED_PASS_PENDING_PEER','pass':True,'tool_version':subprocess.check_output([TOOL,'--version'],text=True).strip(),'source_order':MODS,'sources':{str(W/(m+'.lean')):sha(W/(m+'.lean')) for m in MODS},'fresh_whole_sources':2,'whole_source_zero_diagnostics':True,'runs':runs,'all_owned_audit':arun,'all_owned_count':len(rows),'per_module':{m:sum(r[0]==m for r in rows) for m in MODS},'public_count':sum(r[2]=='false' and r[3]=='false' for r in rows),'private_count':sum(r[3]=='true' for r in rows),'all_owned_private_generated_included':True,'only_standard_three_axioms':True,'strict_safety':True,'actual_loader_count':len(final),'reused_old_modules':len(prior),'provenance_banks':counts,'all_old_selected_main_and_controls_fixed':True,'new_target_loaders_exact_fresh':True,'generic_J_dependency_root_accepted':True,'generic_J_root_receipt_sha256':sha(J/'root-acceptance.json'),'generic_J_frozen_files_checked':len(jfreeze['files']),'RegularFamilyOperations_root_accepted':True,'RegularFamilyOperations_peer_artifacts_checked':len(opsfreeze['artifacts']),'p2_geometry_author_final_frozen':True,'p2_geometry_root_acceptance_claimed':False,'p2_geometry_final_sha256':sha(GEO/'FINAL_FREEZE.json'),'p2_geometry_frozen_files_checked':len(gfreeze['files']),'old_closure_rebuilt':False,'old_companions_all_rehashed':False,'actual_total_regular_F_produced':True,'whole_original_front_proved':True,'same_original_h_common_N_epsilon_t_agreement_proved':True,'actual_parameter_preserving_endpoint_H_and_regular_innerAnnulus_hnew_produced':True,'whole_closed_seam_disk_avoidance_proved':True,'output_q_J_or_regular_F_as_input':False,'explicit_special_W_and_whole_M1_intersection_factorization_retained':True,'full_p2_extension_proved':False,'full_B_S2_or_poincare_claimed':False,'git_operations':False,'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(OUT/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','all_owned_count','per_module','public_count','private_count','actual_loader_count','provenance_banks']},indent=2))
