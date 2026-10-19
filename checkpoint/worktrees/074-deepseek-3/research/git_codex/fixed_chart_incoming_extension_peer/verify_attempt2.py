import json,hashlib,os,subprocess,time
from pathlib import Path
BASE=Path(__file__).resolve().parent;W=BASE/'attempt2';W.mkdir(exist_ok=False);A=BASE.parent/'fixed_chart_incoming_extension';S=A/'FixedChartIncomingExtension.lean'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
save=lambda n,v:(W/n).write_text(json.dumps(v,indent=2)+'\n')
assert sha(S)=='06d1ff7e43a69f172c51df8f9a87a06aa40a4134e4598781f8056f98b22cb7f8'
C=json.loads((A/'evidence/environment.json').read_text());O=W/'objects';O.mkdir(exist_ok=False)
paths=[Path(p) for p in C['LEAN_PATH'].split(':') if Path(p)!=A/'evidence/objects'];assert all(not (p/'FixedChartIncomingExtension.olean').exists() for p in paths)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=':'.join(map(str,[O,*paths]))
old=json.loads((A/'evidence/old-main-object-lock.json').read_text());locks=json.loads((A/'evidence/input-locks.json').read_text());locks[str(S)]=sha(S);locks[str(Path(__file__).resolve())]=sha(__file__)
for p,h in locks.items():assert sha(p)==h,p
for m,r in old.items():assert sha(r['physical_object'])==r['sha256'],m
runs=[]
def run(stage,args,stdin=None):
 t=time.monotonic();r=subprocess.run([C['tool'],*args],cwd=A,env=env,input=stdin,text=True,capture_output=True,timeout=300);log=r.stdout+r.stderr;(W/(stage+'.log')).write_text(log)
 runs.append({'stage':stage,'exit_code':r.returncode,'elapsed_seconds':time.monotonic()-t,'command':[C['tool'],*args]});save('runs.json',runs)
 print(stage,r.returncode,flush=True);assert r.returncode==0;assert 'error:' not in log and 'warning:' not in log
 return log
log=run('fresh',['-DautoImplicit=false','-DmaxHeartbeats=3000000','--root='+str(A),str(S),'-o',str(O/'FixedChartIncomingExtension.olean')]);assert not log.strip()
reader=W/'AllOwned.lean';reader.write_text('import FixedChartIncomingExtension\nimport Lean\n'+r"""open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if owner == `FixedChartIncomingExtension then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{n}\t{axs.toList}"
""")
log=run('native',['--stdin'],reader.read_text());loads={l.split('\t',2)[1]:l.split('\t',2)[2] for l in log.splitlines() if l.startswith('LOAD\t')};decls=[l for l in log.splitlines() if l.startswith('DECL\t')];assert len(decls)==1
assert loads['FixedChartIncomingExtension']==str(O/'FixedChartIncomingExtension.olean');assert set(loads)==set(old)|{'FixedChartIncomingExtension'}
for m,r in old.items():assert loads[m]==r['selected_object'] and sha(r['physical_object'])==r['sha256'],m
for p,h in locks.items():assert sha(p)==h,p
save('verification.json',{'status':'CODEX_INTERNAL_NONAUTHOR_PASS_PENDING_RECIPROCAL_AND_SAMPLE_CHAIN','source_sha256':sha(S),'fresh_targets':1,'owned_count':1,'all_owned_standard_axioms_and_safety':True,'actual_loader_count':len(loads),'old_main_object_pairs_unchanged':len(old),'input_locks_unchanged':len(locks),'no_author_or_development_target_fallback':True,'dependency_closure_newly_accepted':False,'full_CX101_proved':False,'runs':runs})
print('FINAL PASS',len(loads),flush=True)
