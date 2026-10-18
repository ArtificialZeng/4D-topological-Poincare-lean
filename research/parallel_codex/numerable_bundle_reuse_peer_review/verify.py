"""Independent complete-source review: 14 full ports + 3 consumer sources + 3 native dependencies.
Every compiled declaration is checked, including private/generated constants.
Old package/canonical/reference prerequisites are exact read-only reuse.
"""
from pathlib import Path
import datetime, difflib, hashlib, importlib.util, json, os, re, subprocess, sys, time
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent; ROOT=W.parents[2]; AUTHOR=W.with_name('numerable_bundle_reuse')
AUTHOR_EV=AUTHOR/'evidence-final'
EV=W/(sys.argv[1] if len(sys.argv)>1 else 'evidence'); O=EV/'objects'
assert not EV.exists(), 'Use a new evidence directory for every attempt'
O.mkdir(parents=True)
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'; FORMAL=ROOT/'stable435/formal'
PKG=[p for p in (FORMAL/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]
SEARCH=[AUTHOR/'ported',AUTHOR,FORMAL,ROOT/'stable435/differential-geometry']+PKG+[ROOT/'toolchains/lean-4.35.0-darwin_aarch64/src/lean',ROOT/'toolchains/lean-4.35.0-darwin_aarch64/src/lean/lake']
BASE=[FORMAL/'.lake/build/lib/lean',ROOT/'stable435/differential-geometry/.lake/build/lib/lean']+[p/'.lake/build/lib/lean' for p in PKG]+[ROOT/'toolchains/lean-4.35.0-darwin_aarch64/lib/lean']
prov=json.loads((AUTHOR/'UPSTREAM_PROVENANCE.json').read_text()); PORT=list(prov['modules'])
CONSUMERS=['ContractibleEuclideanBundle','SectionPreservingTrivialization','MicrobundleBundleReduction']
TARGETS=PORT+CONSUMERS
sp=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py'); parser=importlib.util.module_from_spec(sp); sp.loader.exec_module(parser)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def rel(p):return str(p.relative_to(ROOT))
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def imports(p):
 out=[];pre=False
 for l in parser.without_comments(p.read_text()).splitlines():
  l=l.strip()
  if not l or l=='module':continue
  if l=='prelude':pre=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',l)
  if not m:break
  out.extend(m[1].split())
 if not pre and 'Init' not in out:out.insert(0,'Init')
 return out
resolved={};order=[]
def resolve(n):
 if n in resolved:return
 f=Path(*n.split('.')).with_suffix('.lean');p=next((s/f for s in SEARCH if(s/f).is_file()),None)
 assert p, ('unresolved-real-header',n)
 resolved[n]=p.resolve()
 for d in imports(p):resolve(d)
 order.append(n)
resolve('ContractibleEuclideanBundle');strict_headers=set(resolved)
assert all(not (n.startswith('Poincare') or n.startswith('DifferentialGeometry')) for n in strict_headers)
resolve('MicrobundleBundleReduction');assert set(TARGETS)<=set(resolved)
freeze=json.loads((AUTHOR/'source-freeze.json').read_text())
authorv=json.loads((AUTHOR_EV/'verification.json').read_text())
assert authorv['pass'] and authorv['sources']==freeze['sources'], 'Require actual author FINAL PASS'
assert len(PORT)==14 and len(CONSUMERS)==3
assert freeze['sources']=={rel(resolved[n]):sha(resolved[n]) for n in TARGETS}
tracked=set(resolved.values()); cache={}; missing=[]
for n,p in sorted(resolved.items()):
 if n in TARGETS:
  assert not re.search(r'\b(?:sorry|admit|sorryAx|unsafe|implemented_by|axiom)\b',parser.without_comments(p.read_text())),n
  continue
 f=Path(*n.split('.')).with_suffix('.olean');src=next((b/f for b in BASE if(b/f).is_file()),None)
 if not src:missing.append(n);continue
 target=src.resolve(); dest=O/f;dest.parent.mkdir(parents=True,exist_ok=True)
 arts=sorted(set([target]+list(target.parent.glob(target.name+'.*'))+list(target.parent.glob(target.stem+'.ir*'))+list(target.parent.glob(target.stem+'.ilean*'))+list(target.parent.glob(target.stem+'.trace'))))
 for a in arts:
  q=dest.parent/a.name; assert not q.exists();q.symlink_to(a.resolve());tracked.add(a.resolve())
 cache[n]=dict(source=rel(p),source_sha256=sha(p),selected_path=rel(src),resolved_path=rel(target),sha256=sha(target),artifacts=[rel(a) for a in arts],mode='existing-readonly-cache')
assert set(missing)=={'Mathlib.Topology.Order.NhdsSet','Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle','Mathlib.Topology.Separation.PerfectlyNormal'},missing
FRESH=[n for n in order if n in TARGETS or n in missing]
assert len(FRESH)==20
save('cache-reuse.json',cache);save('resolved-real-headers.json',{n:rel(p) for n,p in resolved.items()});save('strict-mathlib-closure.json',sorted(strict_headers))
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=str(O)
save('environment.json',dict(LEAN_PATH=str(O),tool=str(TOOL),cwd=str(FORMAL),source_search_paths=list(map(str,SEARCH)),fresh_order=FRESH,excluded_author_objects=[str(AUTHOR/'development/objects'),str(AUTHOR/'bridge-development/objects'),str(AUTHOR/'evidence/objects'),str(AUTHOR_EV/'objects')],strict_port_and_R4_closure_excludes_project_and_reference=True))
for d in [FORMAL,ROOT/'stable435/differential-geometry']+PKG:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if(d/n).is_file():tracked.add((d/n).resolve())
tracked.update([Path(__file__).resolve(),AUTHOR/'source-freeze.json',AUTHOR/'UPSTREAM_PROVENANCE.json',AUTHOR/'LICENSE',AUTHOR/'UPSTREAM_LICENSE_NOTE.md',AUTHOR_EV/'verification.json',AUTHOR_EV/'public-census.json',TOOL,ROOT/'research/build435stable/verify-current.py',EV/'environment.json'])
for q in prov['modules'].values():
 p=ROOT/q['upstream_source'];assert sha(p)==q['upstream_sha256'];tracked.add(p)
for n in ['repository-source.tar.gz','REPOSITORY_FREEZE.json','NUMERABLE_IMPORT_SCOPE.json','lean-toolchain','lakefile.toml','lake-manifest.json']:
 p=ROOT/'research/mathlib_open_pr_audit/external_classifying_bundles'/n
 if p.is_file():tracked.add(p)
(EV/'diffs').mkdir()
for n,d in prov['modules'].items():
 original=ROOT/d['upstream_source'];ported=ROOT/d['ported_source']
 diff=''.join(difflib.unified_diff(original.read_text().splitlines(True),ported.read_text().splitlines(True),fromfile=d['upstream_source'],tofile=d['ported_source']))
 dest=EV/'diffs'/(n+'.diff');dest.write_text(diff);tracked.add(dest)
save('source-freeze.json',freeze);tracked.add(EV/'source-freeze.json')
probe=EV/'AllDeclarations.lean'
probe.write_text('import MicrobundleBundleReduction\nopen Lean Elab Command in\nrun_cmd do\n  let env ← getEnv\n  let targets : Array Name := #['+', '.join('`'+n for n in FRESH)+']\n  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]\n  liftIO do\n    for m in env.header.moduleNames do\n      IO.println s!"LOAD\\t{m}\\t{← findOLean m}"\n  for (n, _) in env.constants.toList do\n    if let some idx := env.getModuleIdxFor? n then\n      let m := env.header.moduleNames[idx.toNat]!\n      if targets.contains m then\n        let axs ← collectAxioms n\n        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"\n        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"\n')
tracked.add(probe)
links={rel(p):str(p.resolve()) for p in O.rglob('*') if p.is_symlink()}
save('overlay-before.json',links)
def hashes():return {rel(p):sha(p) for p in sorted(tracked)}
before=hashes();save('hashes-before.json',before);runs=[]
def run(stage,p,module=None):
 root=p.parents[len(module.split('.'))-1] if module else p.parent
 out=O/Path(*module.split('.')).with_suffix('.olean') if module else None
 if out:
  assert not out.exists(), ('target object fallback',module)
  out.parent.mkdir(parents=True,exist_ok=True)
 cmd=[str(TOOL),'-DautoImplicit=false','--root='+str(root),str(p)]
 if out:cmd+=['-o',str(out)]
 ib=sha(p);st=time.monotonic();q=subprocess.run(cmd,cwd=FORMAL,env=env,capture_output=True,text=True);log=q.stdout+q.stderr;(EV/(stage+'.log')).write_text(log)
 r=dict(stage=stage,module=module,command=cmd,output=rel(out) if out else None,exit_code=q.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),seconds=round(time.monotonic()-st,3),source_sha256_before=ib,source_sha256_after=sha(p))
 if out and not q.returncode:r['object_sha256']=sha(out)
 runs.append(r);save('runs.json',runs);print(stage,q.returncode,len(log.encode()),flush=True)
 if q.returncode or (module and log):print(log,flush=True);raise SystemExit(1)
 return log
print('FRESH',len(FRESH),'headers',len(resolved),'hashes',len(before),flush=True)
for n in FRESH:run(n,resolved[n],n)
census={n:[] for n in FRESH};compiled=[];queries=[];loaded={};axs=set()
for l in run('AllDeclarations',probe).splitlines():
 if l.startswith('LOAD\t'):
  _,m,path=l.split('\t');loaded[m]=path
 elif l.startswith('DECL\t'):
  _,m,n,i,p,a=l.split('\t');aa=[x.strip() for x in a.strip('[]').split(',') if x.strip()];axs.update(aa)
  compiled.append(dict(module=m,name=n,internal=i,private=p,axioms=aa))
  if i==p=='false':census[m].append(n);queries.append(n)
assert all(census.values()),census
author_census=json.loads((AUTHOR_EV/'public-census.json').read_text())
assert {m:set(ns) for m,ns in census.items()}=={m:set(ns) for m,ns in author_census.items()}, 'Independent/public author census mismatch'
assert set(loaded)==set(resolved),('actual loader/header mismatch',set(loaded)^set(resolved))
assert all(Path(path)==O/Path(*n.split('.')).with_suffix('.olean') for n,path in loaded.items())
save('compiled-declarations.json',compiled);save('public-census.json',census);save('actual-loader-paths.json',loaded)
reported=queries;axs=sorted(axs)
after=hashes();save('hashes-after.json',after);afterlinks={rel(p):str(p.resolve()) for p in O.rglob('*') if p.is_symlink()};save('overlay-after.json',afterlinks);save('fresh-object-hashes.json',{rel(p):sha(p) for p in O.rglob('*') if p.is_file() and not p.is_symlink()})
passed=before==after and links==afterlinks and reported==queries and set(axs)<={'propext','Classical.choice','Quot.sound'} and all(r['exit_code']==r['warnings']==0 for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:len(FRESH)])
v=dict(sources=freeze['sources'],fresh_source_count=len(FRESH),ported_source_count=len(PORT),consumer_source_count=len(CONSUMERS),all_public_count=len(queries),public_counts={n:len(v) for n,v in census.items()},axioms=axs,actual_header_source_count=len(resolved),strict_mathlib_header_count=len(strict_headers),implicit_Init_included=True,tracked_hash_count=len(before),hashes_unchanged=before==after,overlay_unchanged=links==afterlinks,toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),runs=runs,independent_review=True,audit_method='Native Lean.collectAxioms on every constant owned by the twenty fresh modules, including private and generated declarations',public_census_matches_author=True,compiled_all_declaration_count=len(compiled),actual_loaded_count=len(loaded),scope='independent complete-source port + actual consumer review, all private/generated declarations checked; old native/package/project cached prerequisites reused, not a whole-repository rebuild',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
v['pass']=passed;save('verification.json',v);print('FINAL',passed,'public',len(queries),flush=True)
raise SystemExit(0 if passed else 1)
