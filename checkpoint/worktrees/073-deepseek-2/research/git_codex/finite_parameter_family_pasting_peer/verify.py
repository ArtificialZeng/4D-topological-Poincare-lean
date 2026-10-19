"""Independent target rebuild and native census; does not change author or old dependencies."""
import hashlib,json,os,re,subprocess,time
from pathlib import Path
W=Path(__file__).resolve().parent
A=W.parent/'finite_parameter_family_pasting'
source=A/'FiniteParameterFamilyPasting.lean'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
save=lambda name,data:(W/name).write_text(json.dumps(data,indent=2)+'\n')
assert sha(source)=='e3ea3485684fcef8f21e89a05decb59a0674627a27c5bed6c8fa4e044f39cd5a'
config=json.loads((A/'evidence/environment.json').read_text())
author_obj=A/'evidence/objects'
prefix=[Path(x) for x in config['LEAN_PATH'].split(os.pathsep) if Path(x)!=author_obj]
assert all(not (p/'FiniteParameterFamilyPasting.olean').exists() for p in prefix)
objects=W/'objects';objects.mkdir(exist_ok=False)
env={k:v for k,v in os.environ.items() if k in ('PATH','HOME','USER','LOGNAME','TMPDIR','LANG')}
env['LEAN_PATH']=os.pathsep.join(map(str,[objects,*prefix]))
tool=config['tool'];runs=[]
pairs=json.loads((A/'evidence/prerequisite-pairs.json').read_text())
tracked={source,Path(tool),Path(__file__),A/'evidence/verification.json',A/'FINAL_FREEZE.json'}
for module,rec in pairs.items():
 assert sha(rec['source'])==rec['source_sha256'],module
 assert sha(rec['physical_object'])==rec['sha256'],module
 tracked.update([Path(rec['source']),Path(rec['physical_object'])])
before={str(p):sha(p) for p in sorted(tracked)};save('hashes-before.json',before)
reader=W/'AllOwned.lean'
reader.write_text('import FiniteParameterFamilyPasting\n'+r"""open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if owner == `FiniteParameterFamilyPasting then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
""")
def run(name,args,stdin=None):
 start=time.monotonic();p=subprocess.run([tool,'-DautoImplicit=false','-DmaxHeartbeats=8000000',*args],cwd=A,env=env,input=stdin,text=True,capture_output=True,timeout=600)
 log=p.stdout+p.stderr;(W/(name+'.log')).write_text(log)
 runs.append({'stage':name,'exit_code':p.returncode,'elapsed_seconds':time.monotonic()-start,'command':[tool,*args],'bytes':len(log.encode())});save('runs.json',runs)
 print(name,p.returncode,len(log),flush=True);assert p.returncode==0
 assert not re.search(r'(^|\n).*?(error:|warning:)',log)
 return log
run('fresh',['--root='+str(A),str(source),'-o',str(objects/'FiniteParameterFamilyPasting.olean')])
log=run('native-all-owned',['--stdin'],reader.read_text())
lines=log.splitlines();decls=[x for x in lines if x.startswith('DECL\t')];assert len(decls)==21
loads={x.split('\t',2)[1]:Path(x.split('\t',2)[2]).resolve() for x in lines if x.startswith('LOAD\t')}
assert len(loads)==len(pairs)+1
for m,rec in pairs.items():assert loads[m]==Path(rec['physical_object']).resolve(),m
assert loads['FiniteParameterFamilyPasting']==(objects/'FiniteParameterFamilyPasting.olean').resolve()
after={str(p):sha(p) for p in sorted(tracked)};save('hashes-after.json',after);assert before==after
save('verification.json',{'status':'CODEX_INTERNAL_NONAUTHOR_PASS_PENDING_CLAUDE','source_sha256':sha(source),'fresh_sources':1,'owned_declarations':len(decls),'native_standard_three_axioms_only':True,'safety_checked_all_owned':True,'actual_loader_count':len(loads),'matched_inherited_source_object_pairs':len(pairs),'author_target_excluded':True,'source_hashes_unchanged':True,'dependency_status':'EXACT_RECORDED_PAIRS; ParameterBaseChange and ClosedCoverLocalHomeomorph still pending reciprocal/root acceptance','full_CX101_proved':False,'runs':runs})
print('FINAL',len(decls),len(loads),flush=True)
