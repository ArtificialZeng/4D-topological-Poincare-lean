from pathlib import Path
import os,json,hashlib,subprocess,datetime
W=Path(__file__).resolve().parent;ROOT=W.parents[2]
OLD=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
VERT=OLD/'research/parallel_codex/lashof_vertical_displacement/independent-review'
MODS=['ThreeHandleGeometry','ThreeHandleCollarDisplacement']
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
receipt=json.loads((VERT/'root-acceptance.json').read_text());assert receipt['status']=='ROOT_ACCEPTED'
assert sha(VERT/'verification.json')==receipt['verification_sha256']
assert sha(VERT/'REPORT.md')==receipt['report_sha256']
vfreeze=json.loads((VERT/'FINAL_REVIEW_FREEZE.json').read_text())
for p,h in vfreeze['files'].items():assert sha(VERT/p)==h,('accepted vertical freeze changed',p)
for p,h in vfreeze['fresh_compiler_artifacts'].items():assert sha(p)==h,p
OUT=W/'evidence';OUT.mkdir(exist_ok=False);OBJ=OUT/'objects';OBJ.mkdir()
cfg=json.loads((W/'development/environment.json').read_text())
paths=[p for p in cfg['LEAN_PATH'].split(':') if not p.startswith(str(W/'development'))]
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='AUTHOR fresh2/all-owned actual p=3 Side3×Free1 physical collar geometry and closed transverse-disk displacement; accepted generic VerticalDisplacement reused; no full p=3 extension claimed.')
(OUT/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
ENV=os.environ.copy();ENV['LEAN_PATH']=cfg['LEAN_PATH'];ENV.pop('LEAN_SYSROOT',None);TOOL=cfg['tool']
SOURCES={m:W/(m+'.lean') for m in MODS}
for p in SOURCES.values():assert all(x not in p.read_text() for x in ['sorry','admit','axiom '])
def run(argv,log,body=None):
 start=datetime.datetime.now(datetime.timezone.utc).isoformat()
 r=subprocess.run(argv,cwd=W,env=ENV,text=True,input=body,capture_output=True,timeout=240)
 (OUT/log).write_text(r.stdout+r.stderr)
 if r.returncode:raise RuntimeError(f'{log}: {r.returncode}: {(r.stdout+r.stderr)[-2400:]}')
 return r,{'argv':argv,'exit_code':r.returncode,'started_utc':start,'log':str(OUT/log),'output_bytes':len((r.stdout+r.stderr).encode())}
def loader(s):return dict(l.split('\t',2)[1:] for l in s.splitlines() if l.startswith('LOAD\t'))
pcode='''import LashofHandleContract
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Tactic
import VerticalDisplacement
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
p,prun=run([TOOL,'--stdin'],'prior-loader.log',pcode);prior=loader(p.stdout)
assert all(m not in prior for m in MODS)
assert not any(m in prior for m in ['TwoHandleGeometry','TwoHandleCollarDisplacement','SampleCollarRegions','InitialCollarPatch','NormalizedHandleExtension','FiniteGridHandleAssembly'])
assert all(m=='LashofHandleContract' or not m.endswith('.LashofHandleContract') for m in prior)
for m in ['CompactTranslationEscape','VerticalDisplacement']:
 assert Path(prior[m]).resolve()==(VERT/'evidence/objects'/(m+'.olean')).resolve(),(m,prior[m])
base=json.loads((ROOT/'research/git_codex/original_cubical_handle_binding/evidence/old-object-lock.json').read_text())
old={};matches=0
for m,p in prior.items():
 h=sha(p);match=m in base and h==base[m]['sha256_before']
 if match:matches+=1
 old[m]={'selected_object':p,'physical_object':str(Path(p).resolve()),'sha256_before':h,'matches_prior_frozen_binding_cache':match}
(OUT/'old-object-lock.json').write_text(json.dumps(old,indent=2)+'\n')
sourcepaths={
'LashofHandleContract':OLD/'research/terminal_codex_wave_20261018/proper_flow_review/resume-003/LashofHandleContract.lean',
'VerticalDisplacement':OLD/'research/parallel_codex/lashof_vertical_displacement/VerticalDisplacement.lean',
'CompactTranslationEscape':OLD/'research/parallel_codex/lashof_vertical_displacement/CompactTranslationEscape.lean',
'Mathlib.Analysis.Normed.Module.Ball.Homeomorph':OLD/'stable435/formal/.lake/packages/mathlib/Mathlib/Analysis/Normed/Module/Ball/Homeomorph.lean',
'Mathlib.Analysis.Normed.Module.Ball.RadialEquiv':OLD/'stable435/formal/.lake/packages/mathlib/Mathlib/Analysis/Normed/Module/Ball/RadialEquiv.lean'}
direct={m:{'source':str(p),'source_sha256':sha(p),'selected_object':prior[m],'object_sha256':sha(prior[m]),'role':'read-only prior dependency, not rebuilt'} for m,p in sourcepaths.items()}
for label,name in [('p2_geometry_template_no_import','TwoHandleGeometry'),('p2_displacement_template_no_import','TwoHandleCollarDisplacement')]:
 p=ROOT/'research/git_codex/two_handle_geometry'/(name+'.lean');direct[label]={'source':str(p),'source_sha256':sha(p),'role':'readonly adapted source; no p2 module loaded'}
(OUT/'direct-source-object-provenance.json').write_text(json.dumps(direct,indent=2)+'\n')
tracked={str(p):sha(p) for p in [*SOURCES.values(),W/'verify.py',W/'TARGET.md',W/'SOURCE_FREEZE.json',OUT/'environment.json',VERT/'root-acceptance.json',VERT/'FINAL_REVIEW_FREEZE.json',VERT/'verification.json',VERT/'REPORT.md',ROOT/'coord/LOCAL_ENVIRONMENT.json',*sourcepaths.values()]}
for m,d in __import__('json').loads((W/'SOURCE_FREEZE.json').read_text())['sources'].items():assert sha(d['source'])==d['sha256'],m
(OUT/'hashes-before.json').write_text(json.dumps(tracked,indent=2)+'\n')
runs=[]
for m,p in SOURCES.items():
 r,rr=run([TOOL,'-DmaxHeartbeats=2000000','--root='+str(W),str(p),'-o',str(OBJ/(m+'.olean'))],m+'.log')
 assert r.stdout+r.stderr=='',m+' diagnostics'
 runs.append(rr)
audit=''.join('import '+m+'\n' for m in MODS)+'''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`ThreeHandleGeometry, `ThreeHandleCollarDisplacement]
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
#check LashofThreeHandleGeometry.axisPolar
#check LashofThreeHandleGeometry.collarPolar
#check LashofThreeHandleGeometry.identity_handle_data
#check LashofThreeHandleGeometry.exists_collar_displacement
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
for p,h in vfreeze['files'].items():assert sha(VERT/p)==h,p
(OUT/'actual-loader.json').write_text(json.dumps(final,indent=2)+'\n')
(OUT/'all-owned.json').write_text(json.dumps(rows,indent=2)+'\n')
(OUT/'hashes-after.json').write_text(json.dumps({p:sha(p) for p in tracked},indent=2)+'\n')
v={'status':'AUTHOR_FRESH2_ALL_OWNED_PASS_PENDING_PEER','pass':True,'tool_version':subprocess.check_output([TOOL,'--version'],text=True).strip(),'source_order':MODS,'sources':{str(p):sha(p) for p in SOURCES.values()},'actual_side':'EuclideanSpace ℝ(Fin3)','actual_free':'EuclideanSpace ℝ(Fin1)','preserves_whole_actual_Side3_vector':True,'whole_closed_Free1_ball_rim_included':True,'fresh_whole_sources':2,'whole_source_zero_diagnostics':True,'runs':runs,'all_owned_audit':arun,'all_owned_count':len(rows),'per_module':{m:sum(r[0]==m for r in rows) for m in MODS},'public_count':sum(r[2]=='false' and r[3]=='false' for r in rows),'all_owned_private_generated_included':True,'only_standard_three_axioms':True,'strict_safety':True,'actual_loader_count':len(final),'reused_old_modules':len(prior),'prior_main_objects_matching_frozen_binding_bank':matches,'additional_selected_native_cache_modules':len(prior)-matches,'all_old_selected_main_and_controls_fixed':True,'new_target_loaders_exact_fresh':True,'generic_vertical_dependency_root_accepted':True,'vertical_receipt_sha256':sha(VERT/'root-acceptance.json'),'vertical_frozen_files_checked':len(vfreeze['files']),'old_closure_rebuilt':False,'old_companions_all_rehashed':False,'full_p3_extension_proved':False,'full_B_S2_or_poincare_claimed':False,'git_operations':False,'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(OUT/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','fresh_whole_sources','all_owned_count','per_module','public_count','actual_loader_count','prior_main_objects_matching_frozen_binding_bank','additional_selected_native_cache_modules']},indent=2))
