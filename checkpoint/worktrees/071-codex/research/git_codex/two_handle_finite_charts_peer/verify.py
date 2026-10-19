from pathlib import Path
import os,json,hashlib,subprocess,datetime,time
W=Path(__file__).resolve().parent;ROOT=W.parents[2];A=W.parent/'two_handle_finite_charts';P=W.parent/'two_handle_geometry_peer'
GEN=Path('/Users/zeng/Lean4D-worktrees/auto-codex-3');MOD='TwoHandleFiniteCharts';SOURCE=A/(MOD+'.lean')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();read=lambda p:json.loads(Path(p).read_text())
def freezecheck(folder):
 d=read(folder/'FINAL_FREEZE.json')
 for p,r in d['files'].items():assert sha(Path(p) if Path(p).is_absolute() else folder/p)==(r['sha256'] if isinstance(r,dict) else r),p
 return d
AF=freezecheck(A);PF=freezecheck(P);AV=read(A/'evidence/verification.json')
assert sha(SOURCE)=='56f56ea07f2a1c70e579bad36fada40a189dd542bb18984e616b215483fe9128';assert AV['all_owned']==13
FROZEN=GEN/'coord/milestones/CX102-TARGET-FACTORIZATION/FROZEN_RECEIPT.json';assert sha(FROZEN)=='db3100691eb8bed21b215488a75bc7391e1ed2d18f534bd64f559984fd66a1b5'
GF=read(FROZEN)
for p,h in GF['files'].items():assert sha(GEN/p)==h,p
SUB=GEN/'coord/handoffs/CX102-TARGET-FACTORIZATION/submission.json';submission=read(SUB);assert submission['candidate_sha']=='33825281c0a1451c7cc07a3e5f12e0c7bc0feda3';assert submission['validation']['freeze_sha256']==sha(FROZEN)
for row in submission['sources']:
 p=GEN/row['path'];assert sha(p)==row['sha256'];raw=p.read_bytes();assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==row['git_blob']
GATE=GEN/GF['final_gate']/'verification.json';GV=read(GATE);assert GV['status']=='AUTHOR_KERNEL_PASS_PENDING_PEER' and GV['all_owned_count']==37
for p,h in GV['target_object_hashes'].items():assert sha(GEN/p)==h,p
OUT=W/'evidence';OUT.mkdir(exist_ok=False);OBJ=OUT/'objects';OBJ.mkdir()
cfg=read(A/'evidence/environment.json');paths=[p for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(A)]
assert all(not (Path(p)/(MOD+'.olean')).exists() for p in paths)
cfg.update(cwd=str(A),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='NONAUTHOR independent fresh1/all13 actual p2 finite charts; generic33825281 AUTHOR37 remains pending Claude/opposite; geometry root internal peer only; no fullp2.')
(OUT/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n');ENV=os.environ.copy();ENV.pop('LEAN_SYSROOT',None);ENV.pop('LEAN_SRC_PATH',None);ENV['LEAN_PATH']=cfg['LEAN_PATH'];ENV['PYTHONDONTWRITEBYTECODE']='1';TOOL=cfg['tool'];runs=[]
def run(argv,name,body=None):
 start=datetime.datetime.now(datetime.timezone.utc).isoformat();t=time.monotonic();r=subprocess.run(argv,input=body,cwd=A,env=ENV,text=True,capture_output=True,timeout=240);s=r.stdout+r.stderr;(OUT/name).write_text(s)
 runs.append({'argv':argv,'exit_code':r.returncode,'started_utc':start,'seconds':time.monotonic()-t,'log':str(OUT/name),'log_sha256':sha(OUT/name),'output_bytes':len(s.encode())})
 if r.returncode:raise RuntimeError(s[-3000:])
 return s
def loader(s):return dict(l.split('\t',2)[1:] for l in s.splitlines() if l.startswith('LOAD\t'))
pcode='''import GenericFiniteFactorizationCover
import TwoHandleGeometry
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
(OUT/'PriorLoader.lean').write_text(pcode);prior=loader(run([TOOL,'--stdin'],'prior-loader.log',pcode));assert MOD not in prior
archive=read(A/'archive-index.json');pairpath=A/archive['evidence/inherited-source-object-pairs.json']['archived_path'];assert sha(pairpath)==archive['evidence/inherited-source-object-pairs.json']['sha256'];bank=read(pairpath)
assert set(prior)==set(bank);assert prior['TwoHandleGeometry']==str(P/'evidence/objects/TwoHandleGeometry.olean')
assert all(m=='LashofHandleContract' or not m.endswith('.LashofHandleContract') for m in prior)
for m in ['CX102GenericFactorizationAudit','LocalRegularAmbientFactorization','FiniteFixedFactorizationCover','NormalizedHandleExtension','FiniteGridHandleAssembly']:assert m not in prior
for m in ['GenericLocalRegularFactorization','GenericFiniteFactorizationCover']:assert Path(prior[m]).resolve()==Path(GV['objects'])/(m+'.olean')
old={}
for m,p in prior.items():
 b=bank[m];h=sha(p);assert str(Path(p).resolve())==b['physical_object'] and h==b['object_sha256'],m
 assert sha(b['source'])==b['source_sha256'],m
 old[m]={'source':b['source'],'source_sha256_before':b['source_sha256'],'selected_object':p,'physical_object':str(Path(p).resolve()),'object_sha256_before':h,'inherited_role':b['role']}
(OUT/'old-source-object-lock.json').write_text(json.dumps(old,indent=2)+'\n')
tracked={str(p):sha(p) for p in [SOURCE,A/'FINAL_FREEZE.json',A/'SOURCE_FREEZE.json',A/'REPORT.md',A/'TARGET.md',A/'evidence/verification.json',A/'archive-index.json',W/'SEMANTIC_REVIEW.md',W/'verify.py',OUT/'environment.json',P/'FINAL_FREEZE.json',P/'evidence/verification.json',FROZEN,SUB,GATE,Path(TOOL),*[(GEN/p) for p in GF['files']]]}
(OUT/'hashes-before.json').write_text(json.dumps(tracked,indent=2)+'\n')
assert all(t not in SOURCE.read_text() for t in ['sorry','admit','axiom '])
s=run([TOOL,'-DautoImplicit=false','-DmaxHeartbeats=4000000','--root='+str(A),str(SOURCE),'-o',str(OBJ/(MOD+'.olean'))],MOD+'.log');assert s==''
audit='''import TwoHandleFiniteCharts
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
   if owner == `TwoHandleFiniteCharts then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Unsafe target declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check @LashofTwoHandleFiniteCharts.exists_finite_attaching_factorization_cover
#check @LashofTwoHandleFiniteCharts.inclusion_handle_witness
#check @LashofGenericRegularAmbient.FixedChart.tau_isLocalHomeomorph
'''
(OUT/'AllOwned.lean').write_text(audit);s=run([TOOL,'--stdin'],'all-owned.log',audit);final=loader(s);rows=[l.split('\t')[1:] for l in s.splitlines() if l.startswith('DECL\t')]
assert set(final)==set(prior)|{MOD};assert final[MOD]==str(OBJ/(MOD+'.olean'));assert len(rows)==13
for m,r in old.items():
 assert final[m]==r['selected_object'];r['object_sha256_after']=sha(r['physical_object']);assert r['object_sha256_before']==r['object_sha256_after'],m
 r['source_sha256_after']=sha(r['source']);assert r['source_sha256_before']==r['source_sha256_after'],m
for p,h in tracked.items():assert sha(p)==h,p
freezecheck(A);freezecheck(P)
for p,h in GF['files'].items():assert sha(GEN/p)==h,p
(OUT/'old-source-object-lock.json').write_text(json.dumps(old,indent=2)+'\n');(OUT/'actual-loader.json').write_text(json.dumps(final,indent=2)+'\n');(OUT/'all-owned.json').write_text(json.dumps(rows,indent=2)+'\n');(OUT/'hashes-after.json').write_text(json.dumps({p:sha(p) for p in tracked},indent=2)+'\n')
prov={'generic_candidate_sha':submission['candidate_sha'],'candidate_binding_from_frozen_handoff_not_new_Git_command':True,'generic_frozen_receipt':str(FROZEN),'generic_frozen_receipt_sha256':sha(FROZEN),'generic_source_hashes':GF['source_hashes'],'generic_source_blobs_reconfirmed':True,'generic_frozen_receipt_items_checked':len(GF['files']),'generic_three_target_objects_reconfirmed':GV['target_object_hashes'],'generic_proof_status':'AUTHOR_FRESH3_ALL37_PENDING_CLAUDE_OPPOSITE_REVIEW_UNCHANGED','generic_new_fresh_or_acceptance':False,'root_geometry_peer_source':'reviewer-authored prior source; root nonauthor peer used','author_archived_pairs_bound_to_final_freeze':str(pairpath)}
(OUT/'prerequisite-provenance.json').write_text(json.dumps(prov,indent=2)+'\n')
v={'status':'NONAUTHOR_INDEPENDENT_FRESH1_ALL13_PASS_CONDITIONAL_ON_DECLARED_PENDING_GENERIC','pass':True,'reviewer_authored_target':False,'reviewer_authored_prior_geometry2':True,'source':str(SOURCE),'source_sha256':sha(SOURCE),'whole_target_lines_read':len(SOURCE.read_text().splitlines()),'fresh_whole_sources':1,'whole_source_zero_diagnostics':True,'all_owned_count':len(rows),'public_count':sum(r[2]=='false' and r[3]=='false' for r in rows),'private_count':sum(r[3]=='true' for r in rows),'all_private_generated_included':True,'std3_axioms_only':True,'strict_safety':True,'tool_version':subprocess.check_output([TOOL,'--version'],text=True).strip(),'runs':runs,'actual_loader_count':len(final),'inherited_source_main_object_pairs_checked_before_after':len(prior),'all_frozen_source_main_controls_unchanged':True,'target_fresh_loader_exact':True,'object_sha256':sha(OBJ/(MOD+'.olean')),'author_final_freeze_sha256':sha(A/'FINAL_FREEZE.json'),'author_frozen_files_checked':len(AF['files']),'root_geometry_peer_frozen_files_checked':len(PF['files']),'generic33825281_author_only_pending_Claude_preserved':True,'generic_old_proofs_rebuilt_or_recensused':False,'old_companion_tree_rehashed':False,'arbitrary_compact_Hausdorff_P_including_empty':True,'arbitrary_Hausdorff_Q_retained':True,'same_original_g_whole_collar_charts':True,'global_injectivity_input':False,'genuine_window_and_inclusion_witness':True,'full_p2_B_S2_Poincare_claimed':False,'Git_commands_or_other_tree_writes':False,'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(OUT/'verification.json').write_text(json.dumps(v,indent=2)+'\n');print(json.dumps({k:v[k] for k in ['status','source_sha256','whole_target_lines_read','all_owned_count','public_count','private_count','actual_loader_count','inherited_source_main_object_pairs_checked_before_after']},indent=2))
