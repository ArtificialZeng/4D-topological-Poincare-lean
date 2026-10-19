from pathlib import Path
import os,json,hashlib,subprocess
w=Path(__file__).resolve().parents[2];d=w/'development/window';c=json.loads((d/'environment.json').read_text());p=w/'CompactModelWindow.lean';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();start=sha(p)
env=os.environ.copy();env['LEAN_PATH']=c['LEAN_PATH'];env.pop('LEAN_SYSROOT',None);tool=c['tool'];cmd=[tool,'-DmaxHeartbeats=1000000','--root='+str(w),str(p),'-o',str(d/'objects/CompactModelWindow.olean')]
r=subprocess.run(cmd,cwd=w,env=env,text=True,capture_output=True);(d/'compile-final.log').write_text(r.stdout+r.stderr)
if r.returncode: print(r.stdout+r.stderr);raise SystemExit(r.returncode)
assert not (r.stdout+r.stderr).strip(),r.stdout+r.stderr
code="""import CompactModelWindow
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   if env.header.moduleNames[i.toNat]! == `CompactModelWindow then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Bad axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
"""
(d/'AllOwned.lean').write_text(code);a=subprocess.run([tool,'--stdin'],input=code,cwd=w,env=env,text=True,capture_output=True);(d/'axioms.log').write_text(a.stdout+a.stderr)
if a.returncode: print(a.stdout+a.stderr);raise SystemExit(a.returncode)
loaders=[l.split('\t',2)[1:] for l in a.stdout.splitlines() if l.startswith('LOAD\t')];decl=[l.split('\t')[1:] for l in a.stdout.splitlines() if l.startswith('DECL\t')]
(d/'actual-loader.json').write_text(json.dumps(loaders,indent=2)+'\n');(d/'all-owned.json').write_text(json.dumps(decl,indent=2)+'\n')
assert dict(loaders)['CompactModelWindow']==str(d/'objects/CompactModelWindow.olean');assert sha(p)==start
legacy=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182');sample=legacy/'research/parallel_codex/lashof_initial_collar_patch/SampleCollarRegions.lean';sp=Path(dict(loaders)['SampleCollarRegions'])
v={'status':'AUTHOR_FRESH_SOURCE_AND_ALL_OWNED_PASS_PENDING_PEER','source':str(p),'source_sha256':start,'official_tool_version':subprocess.check_output([tool,'--version'],text=True).strip(),'compile_command':cmd,'whole_source_exit':r.returncode,'whole_source_diagnostics':r.stdout+r.stderr,'all_owned_exit':a.returncode,'all_owned_count':len(decl),'public_count':sum(x[1]=='false' and x[2]=='false' for x in decl),'allowed_axioms':['propext','Classical.choice','Quot.sound'],'target_object':str(d/'objects/CompactModelWindow.olean'),'target_object_sha256':sha(d/'objects/CompactModelWindow.olean'),'target_from_own_worktree':True,'own_source_hash_unchanged':True,'actual_loader_count':len(loaders),'sample_module':'SampleCollarRegions','sample_source':str(sample),'sample_source_sha256':sha(sample),'sample_object':str(sp),'sample_object_sha256':sha(sp),'sample_dependency_status':'Existing author fresh cache reused; no peer/root acceptance for SampleCollarRegions claimed here. Original module identity matches CX001. Older accepted closure reused read-only, not rebuilt/re-reviewed.','peer_review_complete':False,'commit':None}
(d/'verification.json').write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n');print(json.dumps(v,ensure_ascii=False,indent=2))
