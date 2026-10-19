from pathlib import Path
import os,json,hashlib,subprocess,datetime,time
W=Path(__file__).resolve().parent;ROOT=W.parents[2]
AUTHOR=W.parent/'two_handle_compression';GEO=W.parent/'two_handle_geometry_peer'
OLD=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
MOD='TwoHandleCollarCompression';SOURCE=AUTHOR/(MOD+'.lean')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def freezecheck(folder):
 d=json.loads((folder/'FINAL_FREEZE.json').read_text())
 for p,r in d['files'].items():assert sha(folder/p)==r['sha256'],p
 return d
freeze=freezecheck(AUTHOR);geo=freezecheck(GEO)
av=json.loads((AUTHOR/'evidence/verification.json').read_text());assert av['status']=='AUTHOR_FRESH1_ALL_OWNED_PASS_PENDING_PEER';assert av['source_sha256']==sha(SOURCE)
assert sha(SOURCE)=='2275974fc171613cacf83618b01f7ac13bbb61f226f9211564a28874ba26c837'
OUT=W/'evidence';OUT.mkdir(exist_ok=False);OBJ=OUT/'objects';OBJ.mkdir()
cfg=json.loads((AUTHOR/'evidence/environment.json').read_text())
paths=[p for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(AUTHOR)]
assert all(not (Path(p)/(MOD+'.olean')).exists() for p in paths)
cfg.update(cwd=str(AUTHOR),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='NONAUTHOR independent fresh1/all-owned compression proof; reviewer authored geometric prerequisite2, not target. No opposite-engineer/Claude/fullp2 claim.')
(OUT/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
ENV=os.environ.copy();ENV.pop('LEAN_SYSROOT',None);ENV.pop('LEAN_SRC_PATH',None);ENV['LEAN_PATH']=cfg['LEAN_PATH'];TOOL=cfg['tool'];runs=[]
def run(argv,name,body=None):
 start=datetime.datetime.now(datetime.timezone.utc).isoformat();t=time.monotonic();r=subprocess.run(argv,input=body,cwd=AUTHOR,env=ENV,text=True,capture_output=True,timeout=240)
 s=r.stdout+r.stderr;(OUT/name).write_text(s);record={'argv':argv,'exit_code':r.returncode,'started_utc':start,'seconds':time.monotonic()-t,'log':str(OUT/name),'output_bytes':len(s.encode()),'log_sha256':sha(OUT/name)};runs.append(record)
 if r.returncode:raise RuntimeError(s[-3000:])
 return s
pcode='''import TwoHandleGeometry
import DifferentialGeometry.Topology.ClosedBall.RadialCompression
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
(OUT/'PriorLoader.lean').write_text(pcode)
def loader(s):return dict(l.split('\t',2)[1:] for l in s.splitlines() if l.startswith('LOAD\t'))
prior=loader(run([TOOL,'--stdin'],'prior-loader.log',pcode));assert MOD not in prior
assert prior['TwoHandleGeometry']==str(GEO/'evidence/objects/TwoHandleGeometry.olean')
assert all(m=='LashofHandleContract' or not m.endswith('.LashofHandleContract') for m in prior)
for m in ['SampleCollarRegions','InitialCollarPatch','FiniteGridHandleAssembly','OriginalCubicalHandleBinding']:assert m not in prior
bank=json.loads((AUTHOR/'evidence/old-object-lock.json').read_text());assert set(prior)==set(bank)
old={}
for m,p in prior.items():
 h=sha(p);assert p==bank[m]['path'] and h==bank[m]['sha256'],m
 old[m]={'selected_object':p,'physical_object':str(Path(p).resolve()),'sha256_before':h,'matches_author_frozen_prior_identity':True}
(OUT/'old-object-lock.json').write_text(json.dumps(old,indent=2)+'\n')
direct={
 'TwoHandleGeometry':W.parent/'two_handle_geometry/TwoHandleGeometry.lean',
 'LashofHandleContract':OLD/'research/terminal_codex_wave_20261018/proper_flow_review/resume-003/LashofHandleContract.lean',
 'DifferentialGeometry.Topology.ClosedBall.RadialCompression':OLD/'stable435/differential-geometry/DifferentialGeometry/Topology/ClosedBall/RadialCompression.lean'}
provenance={m:{'source':str(p),'source_sha256':sha(p),'selected_object':prior[m],'object_sha256':sha(prior[m]),'role':'read-only prior source/object, not rebuilt; geometry source reviewer-authored'} for m,p in direct.items()}
(OUT/'direct-source-object-provenance.json').write_text(json.dumps(provenance,indent=2)+'\n')
tracked={str(p):sha(p) for p in [SOURCE,AUTHOR/'FINAL_FREEZE.json',AUTHOR/'REPORT.md',AUTHOR/'TARGET.md',AUTHOR/'evidence/verification.json',GEO/'FINAL_FREEZE.json',GEO/'REPORT.md',GEO/'evidence/verification.json',W/'SEMANTIC_REVIEW.md',W/'verify.py',OUT/'environment.json',*direct.values(),Path(TOOL)]}
(OUT/'hashes-before.json').write_text(json.dumps(tracked,indent=2)+'\n')
assert all(s not in SOURCE.read_text() for s in ['sorry','admit','axiom '])
s=run([TOOL,'-DautoImplicit=false','-DmaxHeartbeats=2000000','--root='+str(AUTHOR),str(SOURCE),'-o',str(OBJ/(MOD+'.olean'))],MOD+'.log');assert s==''
audit='''import TwoHandleCollarCompression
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
   if owner == `TwoHandleCollarCompression then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Unsafe target declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check LashofTwoHandleCompression.exists_collar_compression
'''
(OUT/'AllOwned.lean').write_text(audit)
s=run([TOOL,'--stdin'],'all-owned.log',audit);final=loader(s);rows=[l.split('\t')[1:] for l in s.splitlines() if l.startswith('DECL\t')]
assert set(final)==set(prior)|{MOD};assert final[MOD]==str(OBJ/(MOD+'.olean'));assert len(rows)==25
for m,r in old.items():
 assert final[m]==r['selected_object'];r['sha256_after']=sha(r['physical_object']);assert r['sha256_before']==r['sha256_after'],m
for p,h in tracked.items():assert sha(p)==h,p
freezecheck(AUTHOR);freezecheck(GEO)
(OUT/'old-object-lock.json').write_text(json.dumps(old,indent=2)+'\n');(OUT/'actual-loader.json').write_text(json.dumps(final,indent=2)+'\n');(OUT/'all-owned.json').write_text(json.dumps(rows,indent=2)+'\n');(OUT/'hashes-after.json').write_text(json.dumps({p:sha(p) for p in tracked},indent=2)+'\n')
v={'status':'NONAUTHOR_INDEPENDENT_FRESH1_ALL25_PASS','pass':True,'mathematical_author':'root','reviewer_authored_target':False,'reviewer_authored_prerequisite':'TwoHandleGeometry (2-source geometry batch); reused root independent geometry peer object','opposite_engineer_or_Claude_acceptance':False,'source':str(SOURCE),'source_sha256':sha(SOURCE),'whole_source_lines_read':len(SOURCE.read_text().splitlines()),'fresh_whole_sources':1,'whole_source_zero_diagnostics':True,'all_owned_count':len(rows),'public_count':sum(r[2]=='false' and r[3]=='false' for r in rows),'private_count':sum(r[3]=='true' for r in rows),'all_private_generated_included':True,'standard_three_axioms_only':True,'strict_safety':True,'tool_version':subprocess.check_output([TOOL,'--version'],text=True).strip(),'runs':runs,'actual_loader_count':len(final),'old_main_objects_rehashed_before_after':len(prior),'all_old_selected_exact_author_freeze_identity':True,'new_target_fresh_loader_exact':True,'new_object_sha256':sha(OBJ/(MOD+'.olean')),'author_final_freeze_sha256':sha(AUTHOR/'FINAL_FREEZE.json'),'author_frozen_files_checked':len(freeze['files']),'geometry_peer_frozen_files_checked':len(geo['files']),'all_source_control_hashes_fixed':True,'old_closure_rebuilt':False,'old_companion_tree_rehashed':False,'true_global_homeomorphism_at_positive_parameter':True,'zero_parameter_used_only_as_continuous_limit':True,'whole_collar_to_arbitrary_open_V_proved':True,'core_setwise_and_attaching_pointwise_proved':True,'expanded_only_mapsTo':True,'full_p2_B_S2_Poincare_claimed':False,'git_operations':False,'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(OUT/'verification.json').write_text(json.dumps(v,indent=2)+'\n');print(json.dumps({k:v[k] for k in ['status','source_sha256','whole_source_lines_read','all_owned_count','public_count','private_count','actual_loader_count','old_main_objects_rehashed_before_after']},indent=2))
