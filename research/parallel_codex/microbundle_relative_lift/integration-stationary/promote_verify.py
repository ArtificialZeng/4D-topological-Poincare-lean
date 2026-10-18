"""One frozen stationary-neighbourhood consumer; native existing697 kept intact."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re,subprocess,time,traceback
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[2];FORMAL=ROOT/'stable435/formal'
M='Poincare4D.Freedman.Smoothing.Microbundle.StationaryNeighbourhoodLift'
SRC=W/'StationaryNeighbourhoodLift.lean';DEST=FORMAL/Path(*M.split('.')).with_suffix('.lean')
NATIVE=FORMAL/'.lake/build/lib/lean';OBJ=EV/'fresh-objects';assert not OBJ.exists();OBJ.mkdir()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2)+'\n')
prior=json.loads((W/'stationary-root-independent/verification.json').read_text());assert prior['pass'] and sha(SRC)==prior['source_sha256']
assert json.loads((W/'integration-relative-map/verification.json').read_text())['phase'].startswith('FINAL PASS')
assert not DEST.exists()
old={str(p.relative_to(ROOT)):sha(p) for p in sorted((FORMAL/'Poincare4D').rglob('*.lean'))};assert len(old)==697
save('old-canonical-hashes.json',old)
s=SRC.read_text();mapping={'RelativeMapHomotopyLift':'Poincare4D.Freedman.Smoothing.Microbundle.RelativeMapHomotopyLift','FormalImmersionReverse':'Poincare4D.Freedman.Smoothing.OpenImmersion.FormalImmersionReverse'}
t=re.sub(r'^import ([A-Za-z0-9_.]+)$',lambda h:'import '+mapping[h[1]] if h[1] in mapping else h[0],s,flags=re.M)
inv={b:a for a,b in mapping.items()};assert re.sub(r'^import ([A-Za-z0-9_.]+)$',lambda h:'import '+inv[h[1]] if h[1] in inv else h[0],t,flags=re.M)==s
assert not re.search(r'\b(?:sorry|admit|axiom)\b',s)
DEST.write_text(t);umbrella=FORMAL/'Poincare4D.lean';(EV/'umbrella-before.lean').write_bytes(umbrella.read_bytes());line='import '+M+'\n';assert line not in umbrella.read_text();umbrella.write_text(umbrella.read_text()+line)
save('promotion.json',dict(old_canonical_count=697,new_canonical_count=698,source=str(SRC),source_sha256=sha(SRC),promoted=str(DEST),promoted_sha256=sha(DEST),module=M,proof_body_unchanged=True,umbrella_added_import=line.strip(),umbrella_sha256=sha(umbrella),non_author_review=str(W/'stationary-root-independent/verification.json')))
C=json.loads((W/'integration/environment.json').read_text());TOOL=C['tool'];paths=C['LEAN_PATH'].split(':')[1:];assert all('/research/' not in x for x in paths)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=':'.join([str(OBJ)]+paths)
tracked={str(ROOT/p):h for p,h in old.items()};cache={};overlay={};runs=[]
def family(p):return sorted(set([p]+list(p.parent.glob(p.name+'.*'))+list(p.parent.glob(p.stem+'.ir*'))+list(p.parent.glob(p.stem+'.ilean'))))
def run(stage,cmd,environ):
 st=time.monotonic();r=subprocess.run(cmd,cwd=FORMAL,env=environ,capture_output=True,text=True);log=r.stdout+r.stderr;(EV/(stage+'.log')).write_text(log);runs.append(dict(stage=stage,command=cmd,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),seconds=time.monotonic()-st));save('runs.json',runs);print(stage,r.returncode,len(log.encode()),flush=True);assert r.returncode==0,log;return log
def lean(stage,p,out=None):
 cmd=[TOOL,'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(FORMAL if out else EV),str(p)]
 if out:out.parent.mkdir(parents=True,exist_ok=True);cmd+=['-o',str(out)]
 log=run(stage,cmd,env)
 if out:assert log==''
 return log
def parse(log):
 assert 'warning:' not in log
 loaded={l.split('\t')[1]:l.split('\t')[2] for l in log.splitlines() if l.startswith('LOAD\t')}
 census={l.split('\t')[2]:l.split('\t')[1] for l in log.splitlines() if l.startswith('CENSUS\t')}
 decl=[]
 for l in log.splitlines():
  if l.startswith('DECL\t'):
   _,n,i,p,ax=l.split('\t');decl.append(dict(name=n,internal=i=='true',private=p=='true',axioms=[x.strip() for x in ax.strip('[]').split(',') if x.strip()]))
 assert len(census)==16233 and len(decl)==3 and sum(not(d['internal'] or d['private']) for d in decl)==1
 return loaded,census,decl
try:
 for p0 in old:
  p=ROOT/p0;assert sha(p)==old[p0];q=NATIVE/p.relative_to(FORMAL).with_suffix('.olean');assert q.is_file()
  for a in family(q):
   b=(OBJ/q.relative_to(NATIVE)).parent/a.name;b.parent.mkdir(parents=True,exist_ok=True);b.symlink_to(a.resolve());overlay[str(b)]=str(a.resolve());cache[str(a.resolve())]=sha(a)
 assert not (NATIVE/Path(*M.split('.')).with_suffix('.olean')).exists()
 tracked.update(cache)
 for p in [SRC,DEST,umbrella,Path(__file__).resolve(),W/'StationaryNeighbourhoodLift-source-freeze.json',W/'stationary-root-independent/verification.json']:
  tracked[str(p)]=sha(p)
 save('hashes-before.json',tracked);save('old-native-object-hashes.json',cache);save('readonly-overlay.json',overlay);save('environment.json',dict(tool=TOOL,cwd=str(FORMAL),LEAN_PATH=env['LEAN_PATH'],scope='Freshone+umbrella;697 accepted native canonical objects reused read-only;no research fallback'))
 lean('StationaryNeighbourhoodLift',DEST,OBJ/Path(*M.split('.')).with_suffix('.olean'));lean('Poincare4D',umbrella,OBJ/'Poincare4D.olean')
 a=EV/'Audit.lean';a.write_text('import Poincare4D\n'+'''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
  for (n,_) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if m.toString.startsWith "Poincare4D." then liftIO <| IO.println s!"CENSUS\\t{m}\\t{n}"
      if m == `'''+M+''' then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{ax.toList}"
''')
 loaded,census,decl=parse(lean('fresh-audit',a));assert Path(loaded[M])==OBJ/Path(*M.split('.')).with_suffix('.olean')
 priorcensus=json.loads((W/'integration-relative-map/default-native-census.json').read_text());assert {n:m for n,m in census.items() if m!=M}==priorcensus
 assert all(sha(Path(p))==h for p,h in tracked.items());save('hashes-after-fresh.json',{p:sha(Path(p)) for p in tracked})
 save('fresh-loader.json',loaded);save('fresh-declarations.json',decl)
 nativeenv=os.environ.copy()
 for k in ['LEAN_PATH','LEAN_SYSROOT','LEAN_SRC_PATH']:nativeenv.pop(k,None)
 LAKE=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lake';nativeenv['PATH']=str(LAKE.parent)+':'+nativeenv.get('PATH','')
 log=run('lake-build',[str(LAKE),'build'],nativeenv)
 jobs=re.findall(r'Build completed successfully \((\d+) jobs\)',log);assert jobs and 'error:' not in log
 lake=dict(exit_code=0,successful_jobs=int(jobs[-1]),module_system_advisories=log.count('which is designed for use with the module system'),warning_lines=sum('warning:' in l for l in log.splitlines()),sorry_warnings=sum('warning:' in l and 'sorry' in l for l in log.splitlines()),research_LEAN_PATH=False,precompiled_objects_copied=False);assert lake['sorry_warnings']==0;save('lake-build.json',lake)
 nloaded,ncensus,ndecl=parse(run('native-audit',[str(LAKE),'env','lean','-DmaxHeartbeats=4000000','--root='+str(EV),str(a)],nativeenv));assert ncensus==census
 assert {d['name']:sorted(d['axioms']) for d in decl}=={d['name']:sorted(d['axioms']) for d in ndecl}
 for m in [M,'Poincare4D']:
  p=NATIVE/Path(*m.split('.')).with_suffix('.olean');assert Path(nloaded[m]).resolve()==p.resolve() and not p.is_symlink()
 assert all(sha(Path(p))==h for p,h in tracked.items());assert all(str(Path(p).resolve())==t for p,t in overlay.items())
 save('hashes-after.json',{p:sha(Path(p)) for p in tracked});save('actual-native-loader.json',nloaded);save('native-census.json',ncensus);save('native-declarations.json',ndecl)
 save('native-new-object-hashes.json',{str(p):sha(p) for m in [M,'Poincare4D'] for p in family(NATIVE/Path(*m.split('.')).with_suffix('.olean')) if p.is_file()})
 v=dict(**{'pass':True},recorded_utc=datetime.now(timezone.utc).isoformat(),promoted_sources=1,whole_fresh_sources=2,old_canonical_sources=697,canonical_sources=698,canonical_census=len(census),new_compiled_count=len(decl),new_public_count=1,axioms=sorted({x for d in decl for x in d['axioms']}),all_old697_native_objects_and_sources_unchanged=True,proof_body_import_only=True,default_build=lake,actual_native_new_names_axioms_equal_fresh=True,actual_loader_count=len(nloaded),source_and_cache_hash_count=len(tracked),scope='Stationary new3declarations actual fresh/default-native checked. Old697/16230 validated canonical declarations carried by unchanged native object+source hashes and exact allcanonical census. No whole old-library rebuild/new vendor patch.',runs=runs)
 save('verification.json',v);(EV/'umbrella-after1.lean').write_bytes(umbrella.read_bytes());print('FINAL PASS698',len(census),len(decl),lake['successful_jobs'],flush=True)
except Exception:
 save('verification.json',dict(**{'pass':False},error=traceback.format_exc(),runs=runs));raise
