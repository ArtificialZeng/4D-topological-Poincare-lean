from pathlib import Path
import os,json,hashlib,subprocess,time
w=Path(__file__).resolve().parents[1]
out=w/'evidence';out.mkdir(exist_ok=False);obj=out/'objects';obj.mkdir()
cfg=json.loads((w/'development/environment.json').read_text());tool=cfg['tool']
paths=[str(obj)]+[p for p in cfg['LEAN_PATH'].split(':') if Path(p).resolve()!=(w/'development/objects').resolve()]
env=os.environ.copy();env['LEAN_PATH']=':'.join(paths);env.pop('LEAN_SYSROOT',None)
cfg.update(LEAN_PATH=env['LEAN_PATH'],cwd=str(w),scope='AUTHOR fresh2 full source and all-owned constants; no target fallback; old flat sample prerequisites explicitly provisional, old source proofs not rebuilt')
(out/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
mods=['ModelWindowSelfCompression','FixedFactorizationChartExtension']
sources={m:w/(m+'.lean') for m in mods};sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();sourcehash={str(p):sha(p) for p in sources.values()}
loader_code='''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
precode='import CompactModelWindow\nimport DifferentialGeometry.Topology.ClosedBall.RadialCompression\nimport FlatCollarGermTransport\nimport NormalizedHandleExtension\n'+loader_code
(out/'OldImports.lean').write_text(precode)
p=subprocess.run([tool,'--stdin'],input=precode,cwd=w,env=env,text=True,capture_output=True);(out/'old-loader.log').write_text(p.stdout+p.stderr)
assert p.returncode==0,p.stdout+p.stderr
before={line.split('\t',2)[1]:line.split('\t',2)[2] for line in p.stdout.splitlines() if line.startswith('LOAD\t')}
oldhash={m:{'selected_object':s,'physical_object':str(Path(s).resolve()),'sha256':sha(s)} for m,s in before.items()}
(out/'old-object-lock.json').write_text(json.dumps(oldhash,indent=2)+'\n')
runs=[]
for m,s in sources.items():
 cmd=[tool,'-DmaxHeartbeats=3000000','--root='+str(w),str(s),'-o',str(obj/(m+'.olean'))];t=time.monotonic();r=subprocess.run(cmd,cwd=w,env=env,text=True,capture_output=True);log=r.stdout+r.stderr;(out/(m+'.log')).write_text(log);runs.append({'module':m,'source':str(s),'argv':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-t,'diagnostics':log})
 assert r.returncode==0 and not log.strip(),log
code=''.join('import '+m+'\n' for m in mods)+loader_code+'''
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`ModelWindowSelfCompression,`FixedFactorizationChartExtension]
 let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Bad axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
'''
(out/'AllOwned.lean').write_text(code)
a=subprocess.run([tool,'--stdin'],input=code,cwd=w,env=env,text=True,capture_output=True);(out/'axioms.log').write_text(a.stdout+a.stderr)
assert a.returncode==0,a.stdout+a.stderr
loads={l.split('\t',2)[1]:l.split('\t',2)[2] for l in a.stdout.splitlines() if l.startswith('LOAD\t')}
decls=[l.split('\t')[1:] for l in a.stdout.splitlines() if l.startswith('DECL\t')]
(out/'actual-loader.json').write_text(json.dumps(loads,indent=2)+'\n');(out/'all-owned.json').write_text(json.dumps(decls,indent=2)+'\n')
assert set(loads)==set(before)|set(mods)
for m in mods: assert loads[m]==str(obj/(m+'.olean'))
for m,rec in oldhash.items(): assert loads[m]==rec['selected_object'] and sha(loads[m])==rec['sha256'],m
for s,h in sourcehash.items(): assert sha(s)==h
assert 'LashofHandleContract' in loads
assert 'Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.LashofHandleContract' not in loads
# Exact direct dependency sources and selected object identities, with honest acceptance roles.
codex=Path('/Users/zeng/Lean4D-worktrees/codex');legacy=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
deps={
 'CompactModelWindow':(codex/'research/git_codex/parameter_local_germ/CompactModelWindow.lean','author checked, frozen parameter-local prerequisite, peer not asserted'),
 'FlatCollarGermTransport':(codex/'research/git_codex/parameter_local_germ/compat/FlatCollarGermTransport.lean','author fresh import-only compatibility source of earlier spatial proof; peer not asserted for compat'),
 'FlatSourceOpenTransport':(codex/'research/git_codex/parameter_local_germ/compat/FlatSourceOpenTransport.lean','author fresh import-only compatibility source of earlier spatial proof'),
 'FlatCollarGermCompression':(codex/'research/git_codex/parameter_local_germ/compat/FlatCollarGermCompression.lean','author fresh import-only compatibility source of earlier spatial proof'),
 'NormalizedHandleExtension':(codex/'research/git_codex/normalized_handle_extension/NormalizedHandleExtension.lean','actual CX001 author proof; independent acceptance not asserted'),
 'SampleCollarRegions':(legacy/'research/parallel_codex/lashof_initial_collar_patch/SampleCollarRegions.lean','original flat sample regions, author-only chain'),
 'TwoStageHandleExtension':(legacy/'research/parallel_codex/lashof_two_stage_handle_extension/TwoStageHandleExtension.lean','frozen development/author producer, peer not asserted'),
 'DifferentialGeometry.Topology.ClosedBall.RadialCompression':(legacy/'stable435/differential-geometry/DifferentialGeometry/Topology/ClosedBall/RadialCompression.lean','read-only reference supported radial homeomorphism proof'),
}
direct={}
for m,(s,role) in deps.items():
 direct[m]={'source':str(s),'source_sha256':sha(s),'selected_object':loads[m],'physical_object':str(Path(loads[m]).resolve()),'object_sha256':sha(loads[m]),'role':role}
(out/'direct-dependencies.json').write_text(json.dumps(direct,indent=2)+'\n')
counts={m:sum(r[0]==m for r in decls) for m in mods}
v={'status':'AUTHOR_FRESH2_ALL_OWNED_PASS_PENDING_PEER_AND_SAMPLE_DEPENDENCY_ACCEPTANCE','tool':tool,'tool_version':subprocess.check_output([tool,'--version'],text=True).strip(),'source_order':mods,'source_sha256':sourcehash,'fresh_targets':2,'runs':runs,'whole_zero_diagnostics':True,'all_owned':len(decls),'owned_by_module':counts,'public':sum(r[2]=='false' and r[3]=='false' for r in decls),'all_owned_standard_three_axioms':True,'all_owned_safe':True,'actual_loaded_modules':len(loads),'old_objects_main_hashes_fixed':len(oldhash),'old_main_object_paths_fixed':True,'old_companion_artifact_hashes_reconfirmed':False,'old_proofs_rebuilt':False,'direct_dependency_sources_and_roles':direct,'source_hashes_fixed':True,'target_fallback':False,'single_flat_contract_identity':True,'objects':str(obj),'new_object_sha256':{m:sha(obj/(m+'.olean')) for m in mods},'formal_prerequisites_all_accepted':False,'peer_review_complete':False,'CX101_complete':False,'git_commit':None}
(out/'verification.json').write_text(json.dumps(v,indent=2)+'\n');print(json.dumps({k:v[k] for k in ['status','all_owned','owned_by_module','public','actual_loaded_modules','old_objects_main_hashes_fixed']},indent=2))
