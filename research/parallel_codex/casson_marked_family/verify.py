"""Fresh author integration: nine complete finite-pair and family-integration sources. Full real headers and selected loader
sidecars are hashed; previously built reference closure is explicit cache reuse.
This is not an independent review or a whole-repository rebuild.
"""
from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;ROOT=W.parents[2];EV=W/'evidence';OBJ=EV/'objects'
EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir()),'Do not overwrite a completed or partial gate'
cfg=json.loads((W/'environment.json').read_text());TOOL=Path(cfg['tool'])
OWN=['FinitePairFromSphere', 'ActualFiniteStandardPair', 'StandardNormalComparison', 'ActualFiniteMarkedPair', 'FinitePairTrace', 'FiniteFamilyReplacement', 'CappedChildrenReplacement', 'ExplicitZeroChildComparison', 'MarkedCappedChildren']
PORT=[]
FRESH=OWN
base=[Path(x) for x in cfg['LEAN_PATH'].split(':')[1:]]
search=list(map(Path,cfg['source_search_paths']))
sp=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def rel(p):return str(p.relative_to(ROOT))
def save(n,x):(EV/n).write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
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
 f=Path(*n.split('.')).with_suffix('.lean');s=next((p/f for p in search if (p/f).is_file()),None)
 assert s is not None,('unresolved header',n)
 resolved[n]=s.resolve()
 for d in imports(s):resolve(d)
 order.append(n)
for n in OWN:resolve(n)
assert set(FRESH)<=set(resolved) and 'Init' in resolved
fresh_order=[n for n in order if n in FRESH]
freeze=json.loads((W/'source-freeze.json').read_text())
assert freeze['sources']=={rel(resolved[n]):sha(resolved[n]) for n in OWN}
assert freeze['compatibility_ports']=={rel(resolved[n]):sha(resolved[n]) for n in PORT}
assert freeze['profile_dependency']=={}
tracked=set(resolved.values());cache={}
newlib_runs=[]
torus=W.with_name('casson_torus_pair_peer_review')
torusEV=torus/'evidence-independent-fresh9-r4'
torusV=torusEV/'verification.json'
assert json.loads(torusV.read_text())['pass']
torusHashes=json.loads((torusEV/'hashes-after.json').read_text())
torusFresh=json.loads((torusEV/'fresh-object-hashes.json').read_text())
standard=W.with_name('casson_standard_handle_peer_review')
assert json.loads((standard/'evidence/verification.json').read_text())['pass']
profileV=W.with_name('casson_torus_profile')/'evidence/verification.json'
assert json.loads(profileV.read_text())['pass']
for n,s in sorted(resolved.items()):
 body=parser.without_comments(s.read_text())
 if n in FRESH:
  assert not re.search(r'\b(?:sorry|admit|sorryAx|unsafe|implemented_by|axiom)\b',body),('forbidden new source',n)
  continue
 f=Path(*n.split('.')).with_suffix('.olean');p=next((b/f for b in base if (b/f).is_file()),None)
 assert p is not None,('missing selected object',n)
 target=p.resolve();dest=OBJ/f;dest.parent.mkdir(parents=True,exist_ok=True)
 artifacts=sorted(set([target]+list(target.parent.glob(target.name+'.*'))+list(target.parent.glob(target.stem+'.ir*'))))
 for a in artifacts:
  q=dest.parent/a.name
  assert not q.exists(),('duplicate overlay',q)
  q.symlink_to(a.resolve());tracked.add(a.resolve())
 matching=[r for r in newlib_runs if r['module']==n and r['source_sha256']==sha(s) and r['exit_code']==0 and r['diagnostic_bytes']==0]
 kind='newly-built-reference-cache' if matching and not p.is_symlink() else 'selected-readonly-cache'
 if matching:
  assert sha(ROOT/matching[-1]['output'])==sha(target),('reference build mismatch',n)
  origin=rel(W/'reference-build/runs.json')
 else:origin='selected cache recorded below; inherited reviewed research and pinned package objects'
 if (torusEV/'objects') in p.parents:
  expected=torusFresh.get(rel(target),torusHashes.get(rel(target)))
  assert expected==sha(target),('torus overlay provenance',n,target)
  assert torusHashes.get(rel(s))==sha(s),('torus actual source changed',n,s)
  origin=rel(torusV)+' (independently accepted r4 closure)'
  kind='independently-accepted-torus-closure'
 elif n=='StandardMarkedBall':
  sv=json.loads((standard/'evidence/verification.json').read_text())
  sf=json.loads((standard/'evidence/fresh-object-hashes.json').read_text())
  assert sv['sources'][rel(s)]==sha(s) and sf[rel(target)]==sha(target)
  origin=rel(standard/'evidence/verification.json')
  kind='independently-accepted-standard-pair'
 cache[n]=dict(source=rel(s),source_sha256=sha(s),selected_path=rel(p),resolved_path=rel(target),sha256=sha(target),artifacts=[rel(a) for a in artifacts],mode=kind,provenance=origin)
save('cache-reuse.json',cache);save('resolved-real-headers.json',{n:rel(s) for n,s in resolved.items()})
# No development own/port/profile object can load: complete overlay is the only path.
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=str(OBJ)
save('environment.json',dict(LEAN_PATH=env['LEAN_PATH'],source_search_paths=list(map(str,search)),tool=str(TOOL),cwd=cfg['cwd'],fresh_order=fresh_order,excluded_author_objects=[str(W/'objects'),str(W/'objects')]))
packages=[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry']+packages:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (d/n).is_file():tracked.add((d/n).resolve())
tracked.update([Path(__file__).resolve(),W/'source-freeze.json',W/'environment.json',TOOL,ROOT/'research/build435stable/verify-current.py',EV/'environment.json',torusV,torusEV/'hashes-after.json',torusEV/'fresh-object-hashes.json',W.with_name('casson_torus_pair')/'source-freeze.json',standard/'evidence/verification.json',standard/'evidence/fresh-object-hashes.json',profileV])
for d in [W/'reference-build',W.with_name('casson_planar_reference_port')]:
 for p in d.glob('*.diff'):tracked.add(p)
for n in PORT:
 tracked.add(ROOT/'stable435/differential-geometry'/Path(*n.split('.')).with_suffix('.lean'))
# Include known accepted histories for actual research dependencies. They are
# provenance, not newly independently reviewed by this author integration.
reviews=[]
for n in ['casson_torus_cell_peer_review','casson_normal_cell_peer_review','casson_torus_coordinates_peer_review','casson_outer_shrink_peer_review','casson_normal_neighborhood_peer_review','casson_normal_product_peer_review','casson_disk_extension_peer_review','casson_outer_mobius_peer_review','casson_whole_cover_peer_review','casson_port_charts_peer_review','casson_page_round7_peer_review','casson_cap_round6_peer_review','older_compression_peer_review']:
 d=W.with_name(n);p=d/'evidence/verification.json';v=json.loads(p.read_text());assert v['pass']
 tracked.add(p);reviews.append(rel(p))
save('accepted-history-index.json',reviews)
def hashes():return {rel(p):sha(p) for p in sorted(tracked)}
before=hashes();save('hashes-before.json',before)
runs=[]
def run(stage,p,module=None):
 if module:root=p.parents[len(module.split('.'))-1];out=OBJ/Path(*module.split('.')).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
 else:root=p.parent;out=None
 cmd=[str(TOOL),'-DmaxHeartbeats=8000000','--root='+str(root),str(p)]
 if out:cmd+=['-o',str(out)]
 st=time.monotonic();q=subprocess.run(cmd,cwd=cfg['cwd'],env=env,capture_output=True,text=True);log=q.stdout+q.stderr
 (EV/(stage+'.log')).write_text(log)
 runs.append(dict(stage=stage,module=module,command=cmd,output=rel(out) if out else None,exit_code=q.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),seconds=round(time.monotonic()-st,3)))
 save('runs.json',runs);print(stage,q.returncode,len(log.encode()),flush=True)
 if q.returncode:print(log,flush=True);raise SystemExit(q.returncode)
 return log
print('FRESH',len(FRESH),'headers',len(resolved),'hashes',len(before),flush=True)
for n in fresh_order:run(n,resolved[n],n)
probe=EV/'DeclarationInventory.lean'
probe.write_text(''.join('import '+n+'\n' for n in OWN)+'open Lean Elab Command in\nrun_cmd do\n  let env ← getEnv\n  let targets : Array Name := #['+', '.join('`'+n for n in FRESH)+']\n  for (n, _) in env.constants.toList do\n    if let some idx := env.getModuleIdxFor? n then\n      let m := env.header.moduleNames[idx.toNat]!\n      if targets.contains m then\n        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}"\n')
compiled=[];queries=[];census={n:[] for n in FRESH}
for l in run('DeclarationInventory',probe).splitlines():
 if l.startswith('DECL\t'):
  _,m,n,i,p=l.split('\t');compiled.append(dict(module=m,name=n,internal=i,private=p))
  if i==p=='false':queries.append(n);census[m].append(n)
assert all(census.values()),census
save('compiled-declarations.json',compiled);save('public-census.json',census)
assert set(census)==set(OWN),('own public census changed',census)
audit=EV/'AxiomAudit.lean';audit.write_text(''.join('import '+n+'\n' for n in OWN)+''.join('#print axioms '+n+'\n' for n in queries))
log=run('AxiomAudit',audit)
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axioms=sorted({x.strip() for a in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for x in a.split(',') if x.strip()})
after=hashes();save('hashes-after.json',after)
freshhash={rel(p):sha(p) for p in OBJ.rglob('*') if p.is_file() and not p.is_symlink()};save('fresh-object-hashes.json',freshhash)
passed=(len(runs)==len(FRESH)+2 and all(x['exit_code']==x['warnings']==0 for x in runs) and all(x['diagnostic_bytes']==0 for x in runs[:len(FRESH)]) and reported==queries and set(axioms)<={'propext','Classical.choice','Quot.sound'} and before==after)
v=dict(pass_=passed,pass_status=passed,sources=freeze['sources'],compatibility_ports=freeze['compatibility_ports'],profile_dependency=freeze['profile_dependency'],fresh_source_count=len(FRESH),own_source_count=len(OWN),own_public_count=sum(len(census[n]) for n in OWN),all_public_count=len(queries),public_counts={n:len(v) for n,v in census.items()},runs=runs,axioms=axioms,actual_header_source_count=len(resolved),implicit_Init_included=True,tracked_hash_count=len(before),hashes_unchanged=before==after,independent_review=False,scope='author integration, fresh9 complete finite and family sources; independently accepted torus r4 and standard model reused; new marked family has not been independently accepted',toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
v['pass']=passed;save('verification.json',v);print('FINAL',passed,flush=True)
raise SystemExit(0 if passed else 1)
