from pathlib import Path
from datetime import datetime,timezone
import os,json,hashlib,subprocess,time
EV=Path(__file__).resolve().parent;REVIEW=EV.parent;ROOT=REVIEW.parents[2];W=ROOT/'research/parallel_codex/edwards_kirby_periodization';F=ROOT/'stable435/formal'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';LAKE=TOOL.with_name('lake');P=W/'ParametricConjugation.lean';NAMES=['CompactEmbeddingFamily','ParametricConjugation'];OBJ=EV/'objects';OBJ.mkdir(exist_ok=False)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2)+'\n')
author_env=json.loads((W/'conjugation-evidence/environment.json').read_text())
base=':'.join(p for p in author_env['LEAN_PATH'].split(':') if '/.lake/packages/' in p or p==str(TOOL.parents[1]/'lib/lean'))
assert base and all('differential-geometry' not in p and 'research/' not in p for p in base.split(':'))
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=str(OBJ)+':'+base
save('environment.json',{'tool':str(TOOL),'cwd':str(F),'LEAN_PATH':env['LEAN_PATH']})
freeze=json.loads((W/'CONJUGATION_SOURCE_FREEZE.json').read_text());assert all(sha(W/(n+'.lean'))==freeze['sources'][n] for n in NAMES)
runs=[]
def run(name,args):
 st=time.monotonic();r=subprocess.run(args,cwd=F,env=env,capture_output=True,text=True);log=r.stdout+r.stderr;(EV/(name+'.log')).write_text(log);runs.append({'stage':name,'command':args,'exit_code':r.returncode,'seconds':time.monotonic()-st,'diagnostic_bytes':len(log.encode())});save('runs.json',runs);print(name,r.returncode,flush=True);assert r.returncode==0 and 'warning:' not in log;return log
before={str(W/(n+'.lean')):sha(W/(n+'.lean')) for n in NAMES};before[str(W/'CONJUGATION_SOURCE_FREEZE.json')]=sha(W/'CONJUGATION_SOURCE_FREEZE.json');save('source-hashes-before.json',before)
old_loader=json.loads((W/'conjugation-evidence/actual-loader.json').read_text());cache_before={}; headers={}
for name,item in old_loader.items():
 if name not in NAMES:
  p=Path(item['resolved_path'])
  for q in p.parent.glob(p.stem+'.*'):
   if q.is_file():cache_before[str(q)]=sha(q)
  parts=p.parts
  if '.lake' in parts:
   marker='/.lake/build/lib/lean/'
   if marker in str(p):
    root,rel=str(p).split(marker,1);src=Path(root)/(rel[:-6]+'.lean')
    if src.exists():headers[str(src)]=sha(src)
  else:
   prefix=TOOL.parents[1]/'lib/lean'
   try:
    rel=p.relative_to(prefix).with_suffix('.lean');src=TOOL.parents[1]/'src/lean'/rel
    if src.exists():headers[str(src)]=sha(src)
   except ValueError:pass
for p in [TOOL, TOOL.parents[1]/'lean-toolchain', F/'lean-toolchain', F/'lakefile.toml', F/'lakefile.lean', F/'lake-manifest.json']:
 if p.is_file():cache_before[str(p)]=sha(p)
save('old-cache-hashes-before.json',cache_before);save('native-source-hashes-before.json',headers)
controls={str(p):sha(p) for p in [Path(__file__).resolve(), W/'conjugation-evidence/verification.json', W/'conjugation-evidence/environment.json', W/'CONSUMER.md', W/'AUTHOR_REPORT.md']}
save('controls-before.json',controls)
for name in NAMES:
 log=run(name,[str(TOOL),'-DautoImplicit=false','--root='+str(W),str(W/(name+'.lean')),'-o',str(OBJ/(name+'.olean'))]);assert not log
A=EV/'AllDeclarations.lean';A.write_text("""import ParametricConjugation
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\t{m}\t{← findOLean m}"
  for (n,_) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if #[`CompactEmbeddingFamily, `ParametricConjugation].contains env.header.moduleNames[i.toNat]! then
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
assert all(loaded[n]['selected_path']==str(OBJ/(n+'.olean')) for n in NAMES)
assert all('research/' not in d['resolved_path'] and 'differential-geometry' not in d['resolved_path'] for m,d in loaded.items() if m not in NAMES)
assert all(m in old_loader and d['resolved_path']==old_loader[m]['resolved_path'] and d['sha256']==old_loader[m]['sha256'] for m,d in loaded.items() if m not in NAMES)
assert len(loaded)==len(old_loader)
assert len(decl)==15 and sum(not(d['internal'] or d['private']) for d in decl)==12
save('actual-loader.json',loaded);save('compiled-declarations.json',decl)
after={p:sha(Path(p)) for p in before};save('source-hashes-after.json',after);assert before==after
cache_after={p:sha(Path(p)) for p in cache_before};save('old-cache-hashes-after.json',cache_after);assert cache_before==cache_after
headers_after={p:sha(Path(p)) for p in headers};save('native-source-hashes-after.json',headers_after);assert headers==headers_after
controls_after={p:sha(Path(p)) for p in controls};save('controls-after.json',controls_after);assert controls==controls_after
v={'native_source_hash_count':len(headers),'native_sources_unchanged':True,'native_toolchain_package_cache_only':True,'author_target_objects_excluded':True,'matched_recorded_native_dependency_paths':True,'actual_loader_includes_init':'Init' in loaded,'pass':True,'source_sha256':sha(P),'fresh_source_count':2,'all_compiled_count':len(decl),'public_count':sum(not (d['internal'] or d['private']) for d in decl),'axioms':sorted({a for d in decl for a in d['axioms']}),'actual_loader_count':len(loaded),'source_hashes_unchanged':True,'old_cache_sidecar_hash_count':len(cache_before),'old_cache_hashes_unchanged':True,'whole_source_zero_diagnostics':True,'author_verification':False,'independent_review':True,'reviewer_is_author_of_either_target':False,'scope':'Fresh two complete sources, actual default-native Mathlib dependencies reused; all selected private/generated/public axioms checked; no full library rebuild','recorded_utc':datetime.now(timezone.utc).isoformat()};save('verification.json',v);print(v,flush=True)
