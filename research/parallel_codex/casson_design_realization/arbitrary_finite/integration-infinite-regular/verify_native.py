"""Actual default-native new declaration audit; old698 carried by exact source/object hashes."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re,subprocess,time,traceback
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[3];F=ROOT/'stable435/formal';NATIVE=F/'.lake/build/lib/lean';REF=ROOT/'stable435/differential-geometry/.lake/build/lib/lean';TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';LAKE=TOOL.with_name('lake')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
save=lambda n,x:(EV/n).write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
P=json.loads((EV/'promotion.json').read_text());fresh=json.loads((EV/'fresh-verification.json').read_text());assert fresh['pass']
lakepath=EV/'lake-build-compatibility.json'
if not lakepath.exists():lakepath=EV/'lake-build-initial.json'
lake=json.loads(lakepath.read_text());assert lake['pass_default_build']
mods={d['module'] for d in P['sources']};compat=set(P['compatibility_prerequisites']);new=mods|compat
before=json.loads((EV/'hashes-before.json').read_text());oldcache=json.loads((EV/'old-native-object-hashes.json').read_text());old=json.loads((EV/'old-canonical-hashes.json').read_text())
assert all(sha(p)==h for p,h in before.items())
assert all(sha(p)==h for p,h in oldcache.items())
E=os.environ.copy()
for k in ['LEAN_PATH','LEAN_SYSROOT','LEAN_SRC_PATH']:E.pop(k,None)
E['PATH']=str(TOOL.parent)+':'+E.get('PATH','')
args=[str(LAKE),'env','lean','-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(EV),str(EV/'AllDeclarations.lean')]
t=time.monotonic();r=subprocess.run(args,cwd=F,env=E,capture_output=True,text=True);log=r.stdout+r.stderr;(EV/'default-native-audit.log').write_text(log)
save('default-native-run.json',dict(command=args,exit_code=r.returncode,seconds=time.monotonic()-t,diagnostic_bytes=len(log.encode())))
assert r.returncode==0 and 'warning:' not in log and 'error:' not in log,log
loaded={};census={};decl=[]
for l in log.splitlines():
 if l.startswith('LOAD\t'):
  _,m,p=l.split('\t');loaded[m]=p
 if l.startswith('CENSUS\t'):
  _,m,n=l.split('\t');census[n]=m
 if l.startswith('DECL\t'):
  _,m,n,i,pr,ax=l.split('\t');decl.append(dict(module=m,name=n,internal=i=='true',private=pr=='true',axioms=[a.strip() for a in ax.strip('[]').split(',') if a.strip()]))
assert census==json.loads((EV/'fresh-canonical-census.json').read_text())
expected=json.loads((EV/'compiled-declarations.json').read_text())
normalize=lambda xs:{d['name']:(d['module'],d['internal'],d['private'],tuple(sorted(d['axioms']))) for d in xs}
assert normalize(decl)==normalize(expected)
for m in mods|{'Poincare4D'}:
 p=NATIVE/Path(*m.split('.')).with_suffix('.olean');assert Path(loaded[m]).resolve()==p.resolve() and p.is_file() and not p.is_symlink(),m
for m in compat:
 p=REF/Path(*m.split('.')).with_suffix('.olean');assert Path(loaded[m]).resolve()==p.resolve() and p.is_file() and not p.is_symlink(),m
assert all('/research/' not in str(Path(p).resolve()) for p in loaded.values())
fresh_loaded=json.loads((EV/'actual-fresh-loader.json').read_text())
assert set(loaded)==set(fresh_loaded)|{'Mathlib.Data.Setoid.Basic'},('unexpected native extra modules',set(loaded)^set(fresh_loaded))
for m,d in P['compatibility_prerequisites'].items():assert sha(ROOT/d['original'])==d['original_sha256']
shim=F/'.lake/packages/mathlib/Mathlib/Data/Setoid/Basic.lean'
save('native-extra-shim.json',dict(module='Mathlib.Data.Setoid.Basic',source=str(shim),source_sha256=sha(shim),source_text=shim.read_text(),selected_object=loaded['Mathlib.Data.Setoid.Basic'],object_sha256=sha(loaded['Mathlib.Data.Setoid.Basic']),actual_reference_source_patch_applied=False))
assert all(sha(p)==h for p,h in before.items());assert all(sha(p)==h for p,h in oldcache.items());assert all(sha(ROOT/p)==h for p,h in old.items())
def family(p):return sorted(set([p]+list(p.parent.glob(p.name+'.*'))+list(p.parent.glob(p.stem+'.ir*'))+list(p.parent.glob(p.stem+'.ilean'))))
newobjects={str(p):sha(p) for m in new|{'Poincare4D'} for p in family((REF if m in compat else NATIVE)/Path(*m.split('.')).with_suffix('.olean')) if p.is_file()}
save('default-native-loader.json',loaded);save('default-native-census.json',census);save('default-native-declarations.json',decl);save('default-native-new-object-hashes.json',newobjects);save('hashes-after-default.json',{p:sha(p) for p in before})
v=dict(**{'pass':True},recorded_utc=datetime.now(timezone.utc).isoformat(),canonical_sources=718,all_canonical_census=len(census),new_canonical_count=20,new_canonical_compiled=fresh['new_canonical_compiled_count'],new_canonical_public=fresh['new_canonical_public_count'],original_reference_sources_built_by_default=2,original_reference_compiled=fresh['compat_compiled_count'],all_new_names_and_axioms_equal_fresh=True,all_new_native_regular_files=True,no_research_object_paths=True,old698_sources_and_native_object_families_unchanged=True,actual_loader_count=len(loaded),all_source_and_cache_hashes_unchanged=True,new_all_compiled_std3=True,whole_old_declarations_reaudited=False,scope='Actual default Lake source build, followed by default-native census of all718 canonical modules and complete transitive axiom audit of new20+2compat declarations incl.private/generated. Old698/16233 carried by unchanged accepted native object families and exact name/owner census.')
save('default-native-verification.json',v)
final=dict(fresh);final.update(dict(phase='FINAL PASS: fresh20+2compat+umbrella;actual defaultLake;default-nativeallnew',recorded_utc=datetime.now(timezone.utc).isoformat(),default_build=lake,default_native=v,vendor_compatibility_source_patch='None: real default build found and source-built the existing Mathlib.Data.Setoid.Basic deprecated shim; both reference original sources remain byte-identical. Fresh prior pass rebuilt accepted import-renamed ports, whose all100 declaration names/axioms are here checked against original-source native builds.',canonical_source_count=718))
save('verification.json',final);print('FINAL NATIVE PASS',len(census),len(decl),len(loaded),flush=True)
