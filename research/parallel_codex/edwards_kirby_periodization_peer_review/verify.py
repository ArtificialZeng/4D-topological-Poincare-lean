from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, subprocess, time
R=Path(__file__).resolve().parent
ROOT=R.parents[2]
A=ROOT/'research/parallel_codex/edwards_kirby_periodization'
EV=R/'evidence'; EV.mkdir(exist_ok=True)
OBJ=EV/'objects'; OBJ.mkdir(exist_ok=False)
F=ROOT/'stable435/formal'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
SOURCE=A/'CompactEmbeddingFamily.lean'
EXPECTED='26357402a845fd410f32eacd5293e68c4bb8caad3d6e2147598f3b4478a72ec2'
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(n,x): (EV/n).write_text(json.dumps(x,indent=2)+'\n')
assert sha(SOURCE)==EXPECTED
assert json.loads((A/'evidence/verification.json').read_text())['pass'] is True
base=subprocess.check_output([str(TOOL.with_name('lake')),'env','printenv','LEAN_PATH'],cwd=F,text=True).strip().split(':')
assert all('/research/' not in p for p in base)
for p in base: assert not (Path(p)/'CompactEmbeddingFamily.olean').exists(), p
E=os.environ.copy();E.pop('LEAN_SYSROOT',None);E['LEAN_PATH']=':'.join([str(OBJ),*base])
save('environment.json',{'tool':str(TOOL),'cwd':str(F),'LEAN_PATH':E['LEAN_PATH'],'author_target_directories_excluded':True,'old_dependency_scope':'Actual selected native Mathlib/package/toolchain objects reused read-only; no old source rebuild.'})
runs=[]
def run(stage,args):
 t=time.monotonic();p=subprocess.run(args,cwd=F,env=E,capture_output=True,text=True)
 log=p.stdout+p.stderr;(EV/(stage+'.log')).write_text(log)
 runs.append({'stage':stage,'command':args,'exit_code':p.returncode,'seconds':time.monotonic()-t,'diagnostic_bytes':len(log.encode())});save('runs.json',runs)
 print(stage,p.returncode,flush=True)
 assert p.returncode==0 and 'warning:' not in log and 'error:' not in log
 return log
imports='import Mathlib.Topology.CompactOpen\nimport Mathlib.Topology.Homeomorph.Lemmas\nimport Mathlib.Topology.Maps.Proper.Basic\n'
probe=EV/'DependencyLoader.lean'
probe.write_text(imports+'''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\t{m}\t{← findOLean m}"
''')
def parse_load(log):
 out={}
 for l in log.splitlines():
  if l.startswith('LOAD\t'):
   _,m,p=l.split('\t');out[m]={'selected_path':p,'resolved_path':str(Path(p).resolve()),'sha256':sha(p)}
 return out
old=parse_load(run('dependency-loader-before',[str(TOOL),'--root='+str(EV),str(probe)]))
assert all('/research/' not in d['resolved_path'] for d in old.values())
tracked={str(SOURCE):sha(SOURCE),str(A/'CompactEmbeddingFamily-source-freeze.json'):sha(A/'CompactEmbeddingFamily-source-freeze.json'),str(A/'evidence/verification.json'):sha(A/'evidence/verification.json'),str(Path(__file__).resolve()):sha(__file__)}
for d in old.values():
 p=Path(d['selected_path']);tracked[str(p)]=sha(p)
 for suffix in ['.private','.server']:
  q=Path(str(p)+suffix)
  if q.exists(): tracked[str(q)]=sha(q)
save('actual-dependencies-before.json',old);save('hashes-before.json',tracked)
log=run('whole-source',[str(TOOL),'-DautoImplicit=false','--root='+str(A),str(SOURCE),'-o',str(OBJ/'CompactEmbeddingFamily.olean')]);assert not log
q=EV/'AllDeclarations.lean'
q.write_text('''import CompactEmbeddingFamily
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\t{m}\t{← findOLean m}"
  for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if env.header.moduleNames[i.toNat]! == `CompactEmbeddingFamily then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{ax.toList}"
''')
log=run('all-declarations',[str(TOOL),'--root='+str(EV),str(q)])
loaded=parse_load(log); assert loaded.pop('CompactEmbeddingFamily')['selected_path']==str(OBJ/'CompactEmbeddingFamily.olean')
assert loaded==old
compiled=[]
for l in log.splitlines():
 if l.startswith('DECL\t'):
  _,n,i,p,a=l.split('\t');compiled.append({'name':n,'internal':i=='true','private':p=='true','axioms':[v.strip() for v in a.strip('[]').split(',') if v.strip()]})
assert len(compiled)==7 and sum(not d['internal'] and not d['private'] for d in compiled)==5
assert {d['name'] for d in compiled}=={d['name'] for d in json.loads((A/'evidence/compiled-declarations.json').read_text())}
after={p:sha(p) for p in tracked}; assert after==tracked
save('hashes-after.json',after);save('actual-loader.json',parse_load(log));save('compiled-declarations.json',compiled)
v={'pass':True,'independent_non_author_review':True,'source_sha256':sha(SOURCE),'fresh_source_count':1,'all_compiled_count':len(compiled),'public_count':5,'generated_internal_count':2,'axioms':sorted({a for d in compiled for a in d['axioms']}),'whole_source_zero_diagnostics':True,'author_target_objects_excluded':True,'fresh_actual_loader_confirmed':True,'actual_loader_count':len(loaded)+1,'reused_old_module_count':len(old),'tracked_hash_count':len(tracked),'all_hashes_unchanged':True,'scope':'One frozen whole new source fresh, all seven compiled declarations audited including generated; actual native Mathlib/package/toolchain dependencies reused, not rebuilt. Not full E-K periodization or gluing.','recorded_utc':datetime.now(timezone.utc).isoformat()}
save('verification.json',v);print(json.dumps(v),flush=True)
