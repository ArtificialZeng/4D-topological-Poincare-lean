"""Independent fresh CylinderIdentity; eight accepted prior-peer objects reused with exact historical provenance."""
from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[2];OBJ=EV/'objects'
assert not OBJ.exists();OBJ.mkdir()
cfg=json.loads((W/'cylinder-stretch-environment.json').read_text());TOOL=Path(cfg['tool']);MOD='CylinderIdentity'; PRIOR=['CompactEmbeddingFamily', 'ParametricConjugation', 'CylinderImageStrip', 'CylinderStretch', 'CylinderStretchControl', 'CylinderOrbitFibers', 'CylinderPasting', 'CylinderQuotient']; FRESH=['CylinderIdentity']; PREV=W/'cylinder-quotient-independent';P=W/(MOD+'.lean')
sp=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
search=[Path(p) for p in cfg['source_search_paths'] if '/.lake/packages/.' not in p and (p==str(W) or '/.lake/packages/' in p or '/toolchains/' in p)];base=[Path(p) for p in cfg['LEAN_PATH'].split(':') if '/.lake/packages/' in p or p==str(TOOL.parents[1]/'lib/lean')]
assert base and search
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
 f=Path(*n.split('.')).with_suffix('.lean');s=next((p/f for p in search if(p/f).is_file()),None);assert s,('source',n);resolved[n]=s.resolve()
 for d in imports(s):resolve(d)
 order.append(n)
resolve(MOD)
freeze=json.loads((W/(MOD+'-source-freeze.json')).read_text());assert freeze['source_sha256']==sha(P)
for n in PRIOR:
 if n!=MOD:assert freeze['dependencies'][rel(W/(n+'.lean'))]==sha(W/(n+'.lean'))
assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b',parser.without_comments(P.read_text()))
tracked=set(resolved.values());cache={}
pv=json.loads((PREV/'verification.json').read_text());pf=json.loads((PREV/'FINAL_FREEZE.json').read_text());assert pv['pass'] and pv['independent_review']
assert sha(PREV/'verification.json')==pf['evidence_sha256']
pa=json.loads((PREV/'hashes-after.json').read_text());pruns={r['stage']:r for r in pv['runs']};provenance={}
for n in PRIOR:
 s=W/(n+'.lean');o=PREV/'objects'/(n+'.olean');r=pruns[n]
 assert r['exit_code']==r['diagnostic_bytes']==r['warnings']==0
 assert r['output']==rel(o) and r['object_sha256']==sha(o)
 assert not o.is_symlink() and o.resolve()==o
 assert pf['source_hashes'][n]==pa[rel(s)]==sha(s)==freeze['dependencies'][rel(s)]
 provenance[n]=dict(peer_verification=rel(PREV/'verification.json'),peer_pass=True,peer_stage=n,peer_run=r,selected_object=rel(o),object_sha256=sha(o),source=rel(s),source_sha256=sha(s),historical_source_hash_matches=True)
save('reviewed-prerequisite-provenance.json',provenance)
tracked.update([PREV/'verification.json',PREV/'FINAL_FREEZE.json',PREV/'hashes-after.json',PREV/'compiled-declarations.json',EV/'reviewed-prerequisite-provenance.json',EV/'author-verification-snapshot.json'])
for n,s in sorted(resolved.items()):
 if n in FRESH:continue
 f=Path(*n.split('.')).with_suffix('.olean');p=(PREV/'objects'/f) if n in PRIOR else next((b/f for b in base if(b/f).is_file()),None);assert p,('object',n);t=p.resolve();assert n in PRIOR or ('/research/' not in str(t) and 'differential-geometry' not in str(t)), ('unreviewed_cache',n,t);q=OBJ/f;q.parent.mkdir(parents=True,exist_ok=True)
 arts=sorted(set([t]+list(t.parent.glob(t.name+'.*'))+list(t.parent.glob(t.stem+'.ir*'))+list(t.parent.glob(t.stem+'.ilean'))))
 for a in arts:(q.parent/a.name).symlink_to(a.resolve());tracked.add(a.resolve())
 cache[n]=dict(source=rel(s),source_sha256=sha(s),selected_path=rel(p),resolved_path=rel(t),sha256=sha(t),artifacts=[rel(a) for a in arts])
save('cache-reuse.json',cache);save('real-headers.json',{n:rel(p) for n,p in resolved.items()})
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=str(OBJ)
save('environment.json',dict(tool=str(TOOL),cwd=cfg['cwd'],LEAN_PATH=str(OBJ),excluded_author_object=str(W/'objects'),source_search_paths=list(map(str,search))))
tracked.update([Path(__file__).resolve(),W/'cylinder-stretch-environment.json',W/(MOD+'-source-freeze.json'),EV/'environment.json',TOOL,ROOT/'research/build435stable/verify-current.py'])
for d in [ROOT/'stable435/formal']+[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if(d/n).is_file():tracked.add((d/n).resolve())
def hashes():return {rel(p):sha(p) for p in sorted(tracked)}
before=hashes();save('hashes-before.json',before);runs=[]
def run(stage,p,out=None):
 cmd=[str(TOOL),'-DautoImplicit=false','--root='+str(p.parent),str(p)]
 if out:cmd+=['-o',str(out)]
 st=time.monotonic();r=subprocess.run(cmd,cwd=cfg['cwd'],env=env,capture_output=True,text=True);log=r.stdout+r.stderr;(EV/(stage+'.log')).write_text(log)
 d=dict(stage=stage,command=cmd,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),seconds=time.monotonic()-st,output=rel(out) if out else None)
 if out and not r.returncode:d['object_sha256']=sha(out)
 runs.append(d);save('runs.json',runs);print(stage,r.returncode,len(log.encode()),flush=True)
 if r.returncode or (out and log):print(log,flush=True);raise SystemExit(1)
 return log
for n in order:
 if n in FRESH:run(n,resolved[n],OBJ/(n+'.olean'))
p=EV/'AllDeclarations.lean';p.write_text('import CylinderIdentity\nopen Lean Elab Command in\nrun_cmd do\n  let env ← getEnv\n  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]\n  liftIO do\n    for m in env.header.moduleNames do\n      IO.println s!"LOAD\\t{m}\\t{← findOLean m}"\n  for (n, _) in env.constants.toList do\n    if let some i := env.getModuleIdxFor? n then\n      if #[`CylinderIdentity].contains env.header.moduleNames[i.toNat]! then\n        let axs ← collectAxioms n\n        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"\n        liftIO <| IO.println s!"DECL\\t{env.header.moduleNames[i.toNat]!}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"\n')
log=run('all-declarations',p);decl=[];loaded={};axs=set()
for l in log.splitlines():
 if l.startswith('LOAD\t'):
  _,n,path=l.split('\t');loaded[n]=path;assert Path(path)==OBJ/Path(*n.split('.')).with_suffix('.olean'),('outsideoverlay',n,path)
 if l.startswith('DECL\t'):
  _,m,n,i,pr,a=l.split('\t');a=[x.strip() for x in a.strip('[]').split(',') if x.strip()];axs.update(a);decl.append(dict(module=m,name=n,internal=i=='true',private=pr=='true',axioms=a))
assert set(loaded)==set(resolved),('loader/header',set(loaded)^set(resolved));assert decl
assert all((OBJ/Path(*n.split('.')).with_suffix('.olean')).resolve()==ROOT/cache[n]['resolved_path'] for n in loaded if n not in FRESH)
author=json.loads((W/'cylinder-identity-evidence/compiled-declarations.json').read_text());assert {(d['module'],d['name']) for d in author if d['module']==MOD}=={(d['module'],d['name']) for d in decl}
save('compiled-declarations.json',decl);save('actual-loader.json',loaded)
after=hashes();save('hashes-after.json',after);pub=[d['name'] for d in decl if not(d['internal'] or d['private'])];save('public-declarations.json',pub)
v=dict(source=rel(P),source_sha256=sha(P),fresh_source_count=len(FRESH),own_source_count=1,fresh_prerequisite_count=0,reused_independent_prerequisite_count=8,all_declaration_count=len(decl),public_count=len(pub),own_public_count=sum(d['module']==MOD and not(d['internal'] or d['private']) for d in decl),public_counts={m:sum(d['module']==m and not(d['internal'] or d['private']) for d in decl) for m in FRESH},axioms=sorted(axs),actual_header_count=len(resolved),implicit_Init_included=True,tracked_hash_count=len(before),hashes_unchanged=before==after,runs=runs,toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),author_verification=False,independent_review=True,author_target_fallback_excluded=True,native_cache_only=False,native_and_explicit_reviewed_cache_only=True,scope='Independent fresh CylinderIdentity only; eight exact proven accepted independent CylinderQuotient-chain objects reused; all new compiled private/generated/public declarations; native dependencies read-only; no author targets and no whole prior-library rebuild',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat());v['pass']=before==after and set(axs)<={'propext','Classical.choice','Quot.sound'} and all(r['exit_code']==r['warnings']==0 for r in runs);save('verification.json',v);print('FINAL',v['pass'],'public',len(pub),'all',len(decl),flush=True)
raise SystemExit(0 if v['pass'] else 1)
