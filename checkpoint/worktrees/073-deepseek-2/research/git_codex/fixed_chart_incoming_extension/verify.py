from pathlib import Path
import os,json,hashlib,subprocess,time
W=Path(__file__).resolve().parent
BASE=W.parent
OUT=W/'evidence';OUT.mkdir(exist_ok=False);OBJ=OUT/'objects';OBJ.mkdir()
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
cfg=json.loads((W/'development/environment.json').read_text());tool=cfg['tool']
module='FixedChartIncomingExtension';source=W/(module+'.lean')
paths=[str(OBJ)]+[p for p in cfg['LEAN_PATH'].split(':')
 if Path(p).resolve()!=(W/'development/objects').resolve()
 and not (Path(p)/(module+'.olean')).exists()]
env=os.environ.copy();env['LEAN_PATH']=':'.join(dict.fromkeys(paths));env.pop('LEAN_SYSROOT',None)
cfg.update(LEAN_PATH=env['LEAN_PATH'],cwd=str(W),scope='AUTHOR fresh1 actual fixed-chart whole-incoming extension; exact nonauthor peer pair2/model-window2 objects; old sample chain still explicitly provisional. No new target fallback; old closure reused read-only.')
(OUT/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
peer_dirs=[BASE/'cubical_incoming_faces_peer',BASE/'model_window_self_compression_peer']
locks={str(source):sha(source),str(W/'TARGET.md'):sha(W/'TARGET.md'),str(W/'verify.py'):sha(W/'verify.py'),str(OUT/'environment.json'):sha(OUT/'environment.json'),tool:sha(tool)}
for p in peer_dirs:
 f=p/'FINAL_REVIEW_FREEZE.json'
 assert f.is_file(),str(f)
 locks[str(f)]=sha(f)
 rec=json.loads(f.read_text())
 for s,h in rec['files'].items():assert sha(s)==h,s
 locks.update(rec['files'])
(OUT/'input-locks.json').write_text(json.dumps(locks,indent=2)+'\n')
loader_code='''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
precode='import CubicalIncomingFaces\nimport FixedFactorizationChartExtension\n'+loader_code
(OUT/'OldImports.lean').write_text(precode)
def run(cmd,input,log):
 t=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,input=input,text=True,capture_output=True,timeout=240)
 (OUT/log).write_text(r.stdout+r.stderr)
 assert r.returncode==0,(log,r.stdout+r.stderr)
 return r,time.monotonic()-t
p,_=run([tool,'--stdin'],precode,'old-loader.log')
old={l.split('\t',2)[1]:l.split('\t',2)[2] for l in p.stdout.splitlines() if l.startswith('LOAD\t')}
expected={'SquareIncomingFaces':peer_dirs[0]/'evidence/objects/SquareIncomingFaces.olean',
 'CubicalIncomingFaces':peer_dirs[0]/'evidence/objects/CubicalIncomingFaces.olean',
 'ModelWindowSelfCompression':peer_dirs[1]/'evidence/objects/ModelWindowSelfCompression.olean',
 'FixedFactorizationChartExtension':peer_dirs[1]/'evidence/objects/FixedFactorizationChartExtension.olean'}
for m,p in expected.items():assert old[m]==str(p),(m,old[m],p)
assert module not in old
assert 'LashofHandleContract' in old
assert 'Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.LashofHandleContract' not in old
oldhash={m:{'selected_object':p,'physical_object':str(Path(p).resolve()),'sha256':sha(p)} for m,p in old.items()}
(OUT/'old-main-object-lock.json').write_text(json.dumps(oldhash,indent=2)+'\n')
sourcehash=sha(source)
cmd=[tool,'-DmaxHeartbeats=3000000','--root='+str(W),str(source),'-o',str(OBJ/(module+'.olean'))]
compiled,seconds=run(cmd,None,module+'.log');assert not compiled.stdout.strip() and not compiled.stderr.strip()
code='import '+module+'\n'+loader_code+'''
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if owner == `FixedChartIncomingExtension then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Unsafe own declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
'''
(OUT/'AllOwned.lean').write_text(code)
a,_=run([tool,'--stdin'],code,'axioms.log')
loads={l.split('\t',2)[1]:l.split('\t',2)[2] for l in a.stdout.splitlines() if l.startswith('LOAD\t')}
decls=[l.split('\t')[1:] for l in a.stdout.splitlines() if l.startswith('DECL\t')]
assert loads[module]==str(OBJ/(module+'.olean'))
assert set(loads)==set(old)|{module}
for m,r in oldhash.items():assert loads[m]==r['selected_object'] and sha(loads[m])==r['sha256'],m
for s,h in locks.items():assert sha(s)==h,s
assert sha(source)==sourcehash
(OUT/'actual-loader.json').write_text(json.dumps(loads,indent=2)+'\n')
(OUT/'all-owned.json').write_text(json.dumps(decls,indent=2)+'\n')
(OUT/'input-locks-after.json').write_text(json.dumps({s:sha(s) for s in locks},indent=2)+'\n')
v={'status':'AUTHOR_FRESH1_ALL_OWNED_PASS_PENDING_PEER_AND_PROVISIONAL_SAMPLE_CHAIN',
 'tool_version':subprocess.check_output([tool,'--version'],text=True).strip(),
 'source':str(source),'source_sha256':sourcehash,'fresh_targets':1,
 'run':{'argv':cmd,'exit_code':compiled.returncode,'seconds':seconds,'diagnostics':''},
 'all_owned_count':len(decls),'public_count':sum(d[2]=='false' and d[3]=='false' for d in decls),
 'all_axioms_exit':a.returncode,'only_standard_three_axioms':True,'own_axiom_unsafe_partial_implemented_by_zero':True,
 'actual_loader_count':len(loads),'old_main_objects_paths_and_hashes_fixed':len(oldhash),
 'fresh_target_path_exact':True,'target_fallback':False,'input_artifact_locks_fixed':len(locks),
 'peer_prerequisite_objects':{m:{'path':str(p),'sha256':sha(p)} for m,p in expected.items()},
 'sample_dependency_chain_all_accepted':False,'old_closure_rebuilt':False,
 'old_companion_families_exhaustively_rechecked':False,
 'objects':str(OBJ),'object_sha256':sha(OBJ/(module+'.olean')),
 'git_operations':False,'model_calls':False,'full_CX101_proved':False,'peer_review_complete':False}
(OUT/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','all_owned_count','public_count','actual_loader_count','old_main_objects_paths_and_hashes_fixed','input_artifact_locks_fixed']},indent=2))
