from pathlib import Path
import os, json, hashlib, subprocess, collections
W=Path(__file__).resolve().parent
ORIGINAL=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
GRID=W.parent/'cubical_grid_incoming'
OUT=W/'evidence';OUT.mkdir(exist_ok=False)
OBJ=OUT/'objects';OBJ.mkdir()
TOOL=ORIGINAL/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
FORMAL=ORIGINAL/'stable435/formal'
PEER=ORIGINAL/'research/parallel_codex/lashof_handle_contract_independent/evidence/objects'
paths=[OBJ,GRID/'evidence/objects',TOOL.parent.parent/'lib/lean',PEER,FORMAL/'.lake/build/lib/lean']
for pkg in ['batteries','Qq','aesop','proofwidgets','importGraph','LeanSearchClient','plausible','mathlib']:
 paths.append(FORMAL/'.lake/packages'/pkg/'.lake/build/lib/lean')
paths.append(ORIGINAL/'stable435/differential-geometry/.lake/build/lib/lean')
assert all(p.is_dir() for p in paths)
ENV=os.environ.copy();ENV['LEAN_PATH']=':'.join(map(str,paths));ENV.pop('LEAN_SYSROOT',None)
cfg={'tool':str(TOOL),'cwd':str(W),'LEAN_PATH':ENV['LEAN_PATH'],'scope':'AUTHOR fresh1/all-owned subordinate-grid source. Frozen previous Grid2 author objects reused read-only pending peer; accepted flat Contract peer/native cache unchanged. No sample or factorization proof imported; full CX101 not claimed.'}
(OUT/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
mods=['SubordinateCubicalGrid'];sources={m:W/(m+'.lean') for m in mods}
sourcehash={str(p):sha(p) for p in sources.values()}
grid_freeze=json.loads((GRID/'FINAL_ARTIFACT_FREEZE.json').read_text())
for p,h in grid_freeze['files'].items():assert sha(p)==h,p

assert all('sorry' not in p.read_text() and 'admit' not in p.read_text() for p in sources.values())
loader_code='''import GridCellParameterization
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
def run(cmd,log,input=None):
 r=subprocess.run(cmd,cwd=W,env=ENV,text=True,input=input,capture_output=True,timeout=240)
 (OUT/log).write_text(r.stdout+r.stderr)
 if r.returncode:raise RuntimeError(f'{log} failed: {r.returncode}: {(r.stdout+r.stderr)[-3000:]}')
 return r
p=run([str(TOOL),'--stdin'],'prior-loader.log',loader_code)
prior=[l.split('\t',2)[1:] for l in p.stdout.splitlines() if l.startswith('LOAD\t')]
pl=dict(prior)
assert pl['LashofHandleContract']==str(PEER/'LashofHandleContract.olean')
assert 'Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.LashofHandleContract' not in pl
tracked={**grid_freeze['files'],str(TOOL):sha(TOOL),str(W/'verify.py'):sha(W/'verify.py'),str(OUT/'environment.json'):sha(OUT/'environment.json'),**sourcehash}
for m,pp in prior:
 p=Path(pp)
 for q in [p,p.with_suffix('.olean.private'),p.with_suffix('.olean.server'),p.with_suffix('.ir')]:
  if q.is_file():tracked[str(q)]=sha(q)
contract=ORIGINAL/'research/terminal_codex_wave_20261018/proper_flow_review/resume-003/LashofHandleContract.lean'
tracked[str(contract)]=sha(contract)
(OUT/'hashes-before.json').write_text(json.dumps(tracked,indent=2)+'\n')
runs=[]
for m,p in sources.items():
 cmd=[str(TOOL),'-DmaxHeartbeats=2000000','--root='+str(W),str(p),'-o',str(OBJ/(m+'.olean'))]
 r=run(cmd,m+'.log')
 assert not r.stdout.strip() and not r.stderr.strip(), m+' had diagnostics'
 runs.append({'module':m,'argv':cmd,'exit_code':r.returncode,'diagnostics':''})
code=''.join('import '+m+'\n' for m in mods)+'''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`SubordinateCubicalGrid]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Unsafe own declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
'''
(OUT/'AllOwned.lean').write_text(code)
r=run([str(TOOL),'--stdin'],'all-owned.log',code)
loader=[l.split('\t',2)[1:] for l in r.stdout.splitlines() if l.startswith('LOAD\t')]
decls=[l.split('\t')[1:] for l in r.stdout.splitlines() if l.startswith('DECL\t')]
lm=dict(loader)
for m in mods:assert lm[m]==str(OBJ/(m+'.olean'))
for m,p in prior:assert lm[m]==p,(m,lm[m],p)
assert set(lm)==set(pl)|set(mods)
for p,h in tracked.items():assert sha(p)==h,p
(OUT/'hashes-after.json').write_text(json.dumps({p:sha(p) for p in tracked},indent=2)+'\n')
(OUT/'actual-loader.json').write_text(json.dumps(loader,indent=2)+'\n')
(OUT/'all-owned.json').write_text(json.dumps(decls,indent=2)+'\n')
counts={m:sum(x[0]==m for x in decls) for m in mods}
v={'status':'AUTHOR_VERIFIED_PENDING_PEER','tool_version':subprocess.check_output([str(TOOL),'--version'],text=True).strip(),'sources':sourcehash,'fresh_whole_sources':1,'runs':runs,'all_owned_count':len(decls),'per_module_owned':counts,'public_count':sum(d[2]=='false' and d[3]=='false' for d in decls),'all_axioms_exit':r.returncode,'only_standard_three_axioms':True,'own_axiom_unsafe_partial_implemented_by_zero':True,'prior_loader_count':len(prior),'actual_loader_count':len(loader),'all_target_paths_exact_fresh':True,'tracked_hash_count':len(tracked),'hashes_unchanged':True,'contract':{'source':str(contract),'source_sha256':sha(contract),'object':pl['LashofHandleContract'],'object_sha256':sha(pl['LashofHandleContract']),'role':'accepted prior flat contract peer object; not recompiled in this batch'},'old_closure_rebuilt':False,'full_CX101_proved':False,'git_operations':False,'model_calls':False}
assert 'Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.LashofHandleContract' not in lm
assert not any(x in lm for x in ['NormalizedHandleExtension','SampleCollarRegions','ParameterLocalGermExtension','UniformParameterTimeFactorization'])
grid_inputs={}
for m in ['CubicalGridIncoming','GridCellParameterization']:
 p=GRID/(m+'.lean');assert lm[m]==str(GRID/'evidence/objects'/(m+'.olean'))
 grid_inputs[m]={'source':str(p),'source_sha256':sha(p),'selected_object':lm[m],'object_sha256':sha(lm[m]),'status':'AUTHOR_VERIFIED_FRESH2_ALL67_PENDING_PEER_REUSED_NOT_REBUILT'}
v.update(grid_inputs=grid_inputs,grid_author_freeze_hash=sha(GRID/'FINAL_ARTIFACT_FREEZE.json'),grid_author_verification_hash=sha(GRID/'evidence/verification.json'),grid_peer_acceptance_claimed=False,old_grid_proofs_rebuilt=False,all_open_cover_subordination_produced=True,source_parameter_cover_only_not_extension_image_containment=True)
(OUT/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','fresh_whole_sources','all_owned_count','per_module_owned','public_count','actual_loader_count','tracked_hash_count']},indent=2))
