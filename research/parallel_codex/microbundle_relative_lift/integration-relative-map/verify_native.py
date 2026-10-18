"""Audit actual default-built new6, carry unchanged accepted691 native objects.
All697 names are enumerated; only the new83 axiom closures need rechecking.
"""
from pathlib import Path
from datetime import datetime,timezone
import json,hashlib,os,subprocess,time
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[2];FORMAL=ROOT/'stable435/formal'
P=json.loads((EV/'promotion.json').read_text());mods={x['module'] for x in P['sources']}
assert json.loads((EV/'lake-build-initial.json').read_text())['exit_code']==0
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
oldobjects=json.loads((EV/'old-native-object-hashes.json').read_text())
assert all(sha(Path(p))==h for p,h in oldobjects.items())
lc='''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    IO.println s!"ENV\\t{← IO.getEnv "LEAN_PATH"}"
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
a=EV/'DefaultNativeAudit.lean';a.write_text('import Poincare4D\n'+lc+'''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods : Array Name := #['''+', '.join('`'+m for m in sorted(mods))+''']
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n,_) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if m.toString.startsWith "Poincare4D." then
        liftIO <| IO.println s!"CENSUS\\t{m}\\t{n}"
      if mods.contains m then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{ax.toList}"
''')
LAKE=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lake';env=os.environ.copy()
for k in ['LEAN_PATH','LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
env['PATH']=str(LAKE.parent)+':'+env.get('PATH','')
cmd=[str(LAKE),'env','lean','-DmaxHeartbeats=4000000','--root='+str(EV),str(a)]
st=time.monotonic();r=subprocess.run(cmd,cwd=FORMAL,env=env,capture_output=True,text=True);log=r.stdout+r.stderr;(EV/'default-native-audit.log').write_text(log);assert r.returncode==0,log
assert 'warning:' not in log
actualenv=[l for l in log.splitlines() if l.startswith('ENV\t')];assert len(actualenv)==1 and '/research/' not in actualenv[0]
loaded={l.split('\t')[1]:l.split('\t')[2] for l in log.splitlines() if l.startswith('LOAD\t')}
census={l.split('\t')[2]:l.split('\t')[1] for l in log.splitlines() if l.startswith('CENSUS\t')}
fresh=json.loads((EV/'compiled-declarations.json').read_text());assert census=={d['name']:d['module'] for d in fresh}
decl=[]
for l in log.splitlines():
 if l.startswith('DECL\t'):
  _,m,n,i,p,ax=l.split('\t');decl.append(dict(module=m,name=n,internal=i=='true',private=p=='true',axioms=[x.strip() for x in ax.strip('[]').split(',') if x.strip()]))
assert {d['name']:sorted(d['axioms']) for d in decl}=={d['name']:sorted(d['axioms']) for d in fresh if d['module'] in mods}
assert len(decl)==83
objects={}
for m in mods|{'Poincare4D'}:
 p=FORMAL/'.lake/build/lib/lean'/Path(*m.split('.')).with_suffix('.olean');assert Path(loaded[m]).resolve()==p.resolve() and not p.is_symlink()
 for q in set([p]+list(p.parent.glob(p.name+'.*'))+list(p.parent.glob(p.stem+'.ir*'))+list(p.parent.glob(p.stem+'.ilean'))):
  if q.is_file():objects[str(q)]=sha(q)
assert all(sha(Path(p))==h for p,h in oldobjects.items())
for p,h in json.loads((EV/'old-canonical-hashes.json').read_text()).items():assert sha(ROOT/p)==h
for p,h in json.loads((EV/'research-input-hashes.json').read_text()).items():assert sha(ROOT/p)==h
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2)+'\n')
save('default-native-loader.json',loaded);save('default-native-census.json',census);save('default-native-new-declarations.json',decl);save('default-native-new-object-hashes.json',objects)
save('default-native-verification.json',dict(**{'pass':True},command=cmd,exit_code=0,seconds=time.monotonic()-st,recorded_utc=datetime.now(timezone.utc).isoformat(),actual_environment=actualenv[0],actual_loader_count=len(loaded),canonical_modules=697,all_canonical_census=len(census),new_native_compiled_count=len(decl),axioms=sorted({x for d in decl for x in d['axioms']}),old691_native_objects_and_sources_unchanged=True,all_canonical_names_and_modules_equal_full_fresh_audit=True,new_native_names_and_axioms_equal_full_fresh_audit=True,no_research_path_or_copied_precompiled_target=True,scope='All697 native canonical names enumerated. New83 native private/generated/public axioms checked. Old691 native objects source/artifact hashes unchanged from full16230 fresh axiom audit; no redundant old-library rebuild or old axiom scan claimed.'))
print('DEFAULT NATIVE PASS',len(census),len(decl),len(loaded),flush=True)
