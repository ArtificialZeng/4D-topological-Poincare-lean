from pathlib import Path
from datetime import datetime,timezone
import os,json,hashlib,subprocess,time
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[2];F=ROOT/'stable435/formal'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';LAKE=TOOL.with_name('lake');P=W/'CompactEmbeddingFamily.lean';OBJ=EV/'objects';OBJ.mkdir(exist_ok=False)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2)+'\n')
base=subprocess.check_output([str(LAKE),'env','printenv','LEAN_PATH'],cwd=F,text=True).strip()
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=str(OBJ)+':'+base
save('environment.json',{'tool':str(TOOL),'cwd':str(F),'LEAN_PATH':env['LEAN_PATH']})
freeze=json.loads((W/'CompactEmbeddingFamily-source-freeze.json').read_text());assert sha(P)==freeze['source_sha256']
runs=[]
def run(name,args):
 st=time.monotonic();r=subprocess.run(args,cwd=F,env=env,capture_output=True,text=True);log=r.stdout+r.stderr;(EV/(name+'.log')).write_text(log);runs.append({'stage':name,'command':args,'exit_code':r.returncode,'seconds':time.monotonic()-st,'diagnostic_bytes':len(log.encode())});save('runs.json',runs);print(name,r.returncode,flush=True);assert r.returncode==0 and 'warning:' not in log;return log
before={str(P):sha(P),str(W/'CompactEmbeddingFamily-source-freeze.json'):sha(W/'CompactEmbeddingFamily-source-freeze.json')};save('source-hashes-before.json',before)
log=run('whole-source',[str(TOOL),'-DautoImplicit=false','--root='+str(W),str(P),'-o',str(OBJ/'CompactEmbeddingFamily.olean')]);assert not log
A=EV/'AllDeclarations.lean';A.write_text("""import CompactEmbeddingFamily
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\t{m}\t{← findOLean m}"
  for (n,_) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if env.header.moduleNames[i.toNat]! == `CompactEmbeddingFamily then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{ax.toList}"
""")
log=run('all-declarations',[str(TOOL),'--root='+str(EV),str(A)]);loaded={};decl=[]
for l in log.splitlines():
 if l.startswith('LOAD\t'):
  _,m,p=l.split('\t');loaded[m]={'selected_path':p,'resolved_path':str(Path(p).resolve()),'sha256':sha(Path(p))}
 if l.startswith('DECL\t'):
  _,n,i,pr,a=l.split('\t');decl.append({'name':n,'internal':i=='true','private':pr=='true','axioms':[x.strip() for x in a.strip('[]').split(',') if x.strip()]})
assert loaded['CompactEmbeddingFamily']['selected_path']==str(OBJ/'CompactEmbeddingFamily.olean')
assert all('research/' not in d['resolved_path'] for m,d in loaded.items() if m!='CompactEmbeddingFamily')
save('actual-loader.json',loaded);save('compiled-declarations.json',decl)
after={p:sha(Path(p)) for p in before};save('source-hashes-after.json',after);assert before==after
v={'pass':True,'source_sha256':sha(P),'fresh_source_count':1,'all_compiled_count':len(decl),'public_count':sum(not (d['internal'] or d['private']) for d in decl),'axioms':sorted({a for d in decl for a in d['axioms']}),'actual_loader_count':len(loaded),'source_hashes_unchanged':True,'whole_source_zero_diagnostics':True,'author_verification':True,'independent_review':False,'scope':'Fresh one complete new source, actual default-native Mathlib dependencies reused; all new private/generated/public axioms checked; no full library rebuild','recorded_utc':datetime.now(timezone.utc).isoformat()};save('verification.json',v);print(v,flush=True)
