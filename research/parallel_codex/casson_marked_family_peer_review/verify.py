"""Independent fresh5 whole-original audit. Run with python3 -B; preserve each attempt.
Only writes under this peer directory. Accepted finite fresh4-r3 complete overlay
is the sole cache input; the five target objects are absent until freshly built.
"""
from pathlib import Path
import collections, datetime, hashlib, json, os, re, subprocess, sys, time
sys.dont_write_bytecode=True
REVIEW=Path(__file__).resolve().parent; ROOT=REVIEW.parents[2]
W=REVIEW.with_name('casson_marked_family')
EV=REVIEW/'evidence-independent-fresh5-r2'
assert not EV.exists(), 'Preserve attempts; use a new evidence directory'
EV.mkdir(); OBJ=EV/'objects'; OBJ.mkdir()
OWN=['FinitePairTrace','FiniteFamilyReplacement','CappedChildrenReplacement','ExplicitZeroChildComparison','MarkedCappedChildren']
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
ALLOWED={'propext','Classical.choice','Quot.sound'}
def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for block in iter(lambda:f.read(1048576),b''):h.update(block)
 return h.hexdigest()
def rel(p):return str(p.relative_to(ROOT))
def read(p):return json.loads(p.read_text())
def save(n,x):(EV/n).write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def clean(source):
 out=[];i=depth=0;string=False
 while i<len(source):
  if depth:
   if source.startswith('/-',i):depth+=1;i+=2
   elif source.startswith('-/',i):depth-=1;i+=2
   else:
    if source[i]=='\n':out.append('\n')
    i+=1
  elif string:
   out.append(source[i])
   if source[i]=='\\' and i+1<len(source):out.append(source[i+1]);i+=2;continue
   if source[i]=='"':string=False
   i+=1
  elif source.startswith('/-',i):depth=1;i+=2
  elif source.startswith('--',i):
   end=source.find('\n',i);i=len(source) if end==-1 else end
  else:
   if source[i]=='"':string=True
   out.append(source[i]);i+=1
 assert depth==0
 return ''.join(out)
def imports(p):
 out=[];pre=False
 for line in clean(p.read_text()).splitlines():
  line=line.strip()
  if not line or line=='module':continue
  if line=='prelude':pre=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  out+=m[1].split()
 if not pre and 'Init' not in out:out.insert(0,'Init')
 return out
preflight=read(REVIEW/'NonpublicAudit-preflight.json')
assert preflight['exit_code']==preflight['warnings']==0 and preflight['input_sha256']==sha(REVIEW/'NonpublicAudit-preflight.lean')
cfg=read(W/'environment.json');assert Path(cfg['tool'])==TOOL
search=list(map(Path,cfg['source_search_paths']));resolved={};edges={};order=[]
def resolve(n):
 if n in resolved:return
 f=Path(*n.split('.')).with_suffix('.lean');p=next((d/f for d in search if (d/f).is_file()),None)
 assert p is not None,('unresolved real header',n)
 resolved[n]=p.resolve();edges[n]=imports(p)
 for dep in edges[n]:resolve(dep)
 order.append(n)
for n in OWN:resolve(n)
fresh_order=[n for n in order if n in OWN];assert set(fresh_order)==set(OWN) and 'Init' in resolved
freeze=read(W/'source-freeze.json');author=read(W/'evidence/verification.json')
assert author['pass'] and not author['independent_review'] and author['sources']==freeze['sources']
ours={rel(resolved[n]):sha(resolved[n]) for n in OWN}
assert all(freeze['sources'][p]==h for p,h in ours.items())
save('source-freeze.json',dict(sources=ours,compatibility_ports={},profile_dependency={},role='independent fresh5 originals'))
for n in OWN:
 p=EV/'frozen-sources'/(n+'.lean');p.parent.mkdir(exist_ok=True);p.write_bytes(resolved[n].read_bytes())
tracked=set(resolved.values())
F=REVIEW.with_name('casson_finite_standard_pair_peer_review')/'evidence-independent-fresh4-r3'
T=REVIEW.with_name('casson_torus_pair_peer_review')/'evidence-independent-fresh9-r4'
S=REVIEW.with_name('casson_standard_handle_peer_review')/'evidence'
closures={}
for d in [F,T,S]:
 v=read(d/'verification.json');h=read(d/'hashes-after.json');fh=read(d/'fresh-object-hashes.json')
 assert v['pass'] and v['independent_review'] and v['hashes_unchanged'] and h==read(d/'hashes-before.json')
 assert h[rel(TOOL)]==sha(TOOL)
 for category in ['sources','compatibility_ports','profile_dependency']:
  for p,digest in v.get(category,{}).items():assert sha(ROOT/p)==digest,('prior frozen source changed',p)
 for name in ['verification.json','hashes-before.json','hashes-after.json','fresh-object-hashes.json','resolved-real-headers.json','cache-reuse.json','environment.json','runs.json','compiled-declarations.json','AxiomAudit.log','public-census.json','source-freeze.json','verify-successful.py','overlay-map.json','overlay-map-before.json','overlay-map-after.json','accepted-closures.json']:
  if (d/name).is_file():tracked.add(d/name)
 tracked.add(d.parent/'REPORT.md')
 closures[d]=(v,h,fh,read(d/'resolved-real-headers.json'),read(d/'cache-reuse.json'))
fv,fhist,ffresh,fheaders,fcache=closures[F]
fmap=read(F/'overlay-map-after.json');assert fmap==read(F/'overlay-map-before.json')
assert fv['fresh_source_count']==4 and fv['all_public_count']==19 and fv['author_finite_pair_objects_loaded']==False
assert fv['accepted_closures']==[rel(T/'verification.json'),rel(S/'verification.json')]
torusfreeze=REVIEW.with_name('casson_torus_pair')/'source-freeze.json';tf=read(torusfreeze)
assert all(tf[k]==closures[T][0][k] for k in ['sources','compatibility_ports','profile_dependency']);tracked.add(torusfreeze)
pattern=re.compile(r'^(?P<private>private\s+)?(?:(?:noncomputable|public|protected)\s+)*(?P<kind>def|abbrev|theorem|lemma|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)',re.M)
sourcecensus={}
for n in OWN:
 body=clean(resolved[n].read_text())
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b',body),('forbidden source token',n)
 sourcecensus[n]=[dict(name=m['name'],kind=m['kind'],private=bool(m['private'])) for m in pattern.finditer(body)]
save('source-census.json',sourcecensus)
cache={};overlay={};modes=collections.Counter()
assert set(resolved)-set(OWN)==set(fheaders),('accepted closure/header mismatch',set(resolved)-set(OWN)-set(fheaders),set(fheaders)-set(resolved))
for n,s in sorted(resolved.items()):
 if n in OWN:continue
 f=Path(*n.split('.')).with_suffix('.olean');p=F/'objects'/f;target=p.resolve()
 assert p.is_file() and fheaders[n]==rel(s) and fhist[rel(s)]==sha(s),('source/loader provenance',n)
 artifacts=sorted(set([target]+list(target.parent.glob(target.name+'.*'))+list(target.parent.glob(target.stem+'.ir*'))))
 if n in fcache:
  old=fcache[n]
  assert old['source']==rel(s) and old['source_sha256']==sha(s) and old['sha256']==sha(target)
  assert (ROOT/old['selected_path']).resolve()==target and set(old['artifacts'])=={rel(a) for a in artifacts}
  origin=old['mode'];accepted=ROOT/old['acceptance'];D=accepted.parent
  assert D in [T,S]
  dv,dh,df,dheaders,dcache=closures[D]
  assert dheaders[n]==rel(s) and dh[rel(s)]==sha(s)
 else:
  assert fv['sources'][rel(s)]==sha(s) and not p.is_symlink()
  origin='independently-built-finite-fresh4-r3'
 for a in artifacts:
  digest=sha(a);assert ffresh.get(rel(a),fhist.get(rel(a)))==digest,('finite accepted artifact changed',n,a)
  oldentry=p.parent/a.name;assert oldentry.is_file() and oldentry.resolve()==a
  if oldentry.is_symlink():assert fmap[rel(oldentry)]==rel(a)
  else:assert rel(a) in ffresh
  if n in fcache:
   assert df.get(rel(a),dh.get(rel(a)))==digest,('underlying accepted artifact changed',n,a)
   assert (D/'objects'/f.parent/a.name).resolve()==a
  q=OBJ/f.parent/a.name;q.parent.mkdir(parents=True,exist_ok=True);assert not q.exists();q.symlink_to(a)
  overlay[rel(q)]=rel(a);tracked.add(a)
 assert not any(target.is_relative_to(REVIEW.with_name(d)) for d in ['casson_marked_family','casson_general_consumer','casson_finite_standard_pair'])
 modes[origin]+=1
 cache[n]=dict(source=rel(s),source_sha256=sha(s),selected_path=rel(p),resolved_path=rel(target),sha256=sha(target),artifacts={rel(a):sha(a) for a in artifacts},mode=origin,acceptance=rel(F/'verification.json'))
save('cache-reuse.json',cache);save('overlay-map-before.json',overlay)
save('resolved-real-headers.json',{n:rel(p) for n,p in resolved.items()});save('import-edges.json',edges)
save('accepted-closures.json',dict(primary=rel(F/'verification.json'),underlying=[rel(T/'verification.json'),rel(S/'verification.json')],module_counts=dict(modes),reference_rebuilds=0))
env=os.environ.copy()
for k in ['LEAN_SYSROOT','LEAN_SRC_PATH','LEAN_PATH']:env.pop(k,None)
env['LEAN_PATH']=str(OBJ);env['PATH']=str(TOOL.parent)+os.pathsep+env['PATH']
save('environment.json',dict(LEAN_PATH=str(OBJ),tool=str(TOOL),cwd=cfg['cwd'],source_search_paths=list(map(str,search)),fresh_order=fresh_order,only_explicit_loader_root=str(OBJ),selected_cache_root=str(F/'objects'),excluded_from_every_cache=OWN,author_target_objects_loaded=False,new_source_fallbacks=[],removed_environment_overrides=['LEAN_SYSROOT','LEAN_SRC_PATH']))
assert all(not (OBJ/(n+'.olean')).exists() for n in OWN)
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry']+[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
 for name in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (d/name).is_file():
   config=(d/name).resolve();assert fhist[rel(config)]==sha(config),('accepted configuration changed',config)
   tracked.add(config)
for name in ['REPORT.md','environment.json','verify.py','source-freeze.json','evidence/verification.json']:tracked.add(W/name)
tracked.update([Path(__file__).resolve(),TOOL,REVIEW/'EndpointContract.lean',REVIEW/'NonpublicAudit-preflight.lean',REVIEW/'NonpublicAudit-preflight.log',REVIEW/'NonpublicAudit-preflight.json'])
inv=EV/'DeclarationInventory.lean'
inv.write_text(''.join('import '+n+'\n' for n in OWN)+'''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[`FinitePairTrace, `FiniteFamilyReplacement, `CappedChildrenReplacement, `ExplicitZeroChildComparison, `MarkedCappedChildren]
  liftIO do
    let sp ← searchPathRef.get
    IO.println s!"SEARCHPATH\\t{sp}"
    for m in env.header.moduleNames do
      IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}"
''')
contract=EV/'EndpointContract.lean';contract.write_bytes((REVIEW/'EndpointContract.lean').read_bytes())
(EV/'verify-executed.py').write_bytes(Path(__file__).read_bytes())
version=subprocess.check_output([str(TOOL),'--version'],text=True).strip()
(EV/'toolchain-version.log').write_text(version+'\n')
assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
for p in EV.rglob('*'):
 if p.is_file() and not p.is_symlink():tracked.add(p)
def hashes():return {rel(p):sha(p) for p in sorted(tracked)}
before=hashes();save('hashes-before.json',before);runs=[]
def run(stage,p,module=None):
 root=p.parents[len(module.split('.'))-1] if module else p.parent
 cmd=[str(TOOL),'-DmaxHeartbeats=8000000','--root='+str(root),str(p)]
 out=OBJ/Path(*module.split('.')).with_suffix('.olean') if module else None
 if out:assert not out.exists();out.parent.mkdir(parents=True,exist_ok=True);cmd+=['-o',str(out)]
 ib=sha(p);st=time.monotonic();q=subprocess.run(cmd,cwd=cfg['cwd'],env=env,capture_output=True,text=True)
 log=q.stdout+q.stderr;(EV/(stage+'.log')).write_text(log)
 runs.append(dict(stage=stage,module=module,command=cmd,output=rel(out) if out else None,exit_code=q.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),seconds=round(time.monotonic()-st,3),input_sha256_before=ib,input_sha256_after=sha(p)))
 save('runs.json',runs);print(stage,q.returncode,len(log.encode()),flush=True)
 if q.returncode:
  print(log,flush=True);save('failure.json',dict(stage=stage,runs=runs));raise SystemExit(q.returncode)
 return log
print('INDEPENDENT FRESH5',len(resolved),'headers',len(before),'hashes',dict(modes),flush=True)
for n in fresh_order:run(n,resolved[n],n)
# Extra semantic contract is preflighted before the definitive recorded check.
run('EndpointContract-preflight',contract)
compiled=[];census={n:[] for n in OWN};loaded={}
for line in run('DeclarationInventory',inv).splitlines():
 if line.startswith('DECL\t'):
  _,m,n,i,p=line.split('\t');compiled.append(dict(module=m,name=n,internal=i,private=p))
  if i==p=='false':census[m].append(n)
 elif line.startswith('LOAD\t'):
  _,m,p=line.split('\t');loaded[m]=p
queries=[q for n in OWN for q in census[n]]
save('compiled-declarations.json',compiled);save('public-census.json',census)
assert len(queries)==len(set(queries))
for n in OWN:
 prefix='Poincare4D.CassonMarkedFamily.' if n=='MarkedCappedChildren' else 'Poincare4D.CassonGeneralConsumer.'
 assert set(census[n])=={prefix+d['name'] for d in sourcecensus[n] if not d['private']},('source/compiled public inventory mismatch',n)
assert [len(census[n]) for n in OWN]==[9,20,14,7,16],('measured public census',census)
assert set(loaded)==set(resolved),('loaded/header mismatch',set(loaded)^set(resolved))
assert all(Path(p)==OBJ/Path(*n.split('.')).with_suffix('.olean') for n,p in loaded.items())
save('actual-loader-paths.json',loaded)
audit=EV/'CompiledAxiomAudit.lean';audit.write_text(''.join('import '+n+'\n' for n in OWN)+''.join('#print axioms '+q+'\n' for q in queries))
log=run('AxiomAudit',audit)
rows=re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log,re.M)
assert [n for n,a in rows]==queries
bydecl={n:sorted(x.strip() for x in a.split(',') if x.strip()) for n,a in rows}
assert all(set(a)<=ALLOWED for a in bydecl.values());save('axioms-by-declaration.json',bydecl)
# Also audit all private helpers and internal generated declarations, retaining all logs.
nonpublic=[d['name'] for d in compiled if d['name'] not in queries]
helperaudit=EV/'NonpublicAxiomAudit.lean'
helperaudit.write_bytes((REVIEW/'NonpublicAudit-preflight.lean').read_bytes())
hlog=run('NonpublicAxiomAudit',helperaudit)
hrows=[line.split('\t',2)[1:] for line in hlog.splitlines() if line.startswith('AXIOM\t')]
assert [n for n,a in hrows]==nonpublic
hby={n:sorted(x.strip() for x in a.strip('[]').split(',') if x.strip()) for n,a in hrows}
assert all(set(a)<=ALLOWED for a in hby.values())
save('nonpublic-axioms-by-declaration.json',hby)
run('EndpointContract',contract)
after=hashes();save('hashes-after.json',after)
freshhash={rel(p):sha(p) for p in sorted(OBJ.rglob('*')) if p.is_file() and not p.is_symlink()};save('fresh-object-hashes.json',freshhash)
overlayafter={rel(p):rel(p.resolve()) for p in sorted(OBJ.rglob('*')) if p.is_symlink()};save('overlay-map-after.json',overlayafter)
passed=(len(runs)==10 and all(r['exit_code']==r['warnings']==0 and r['input_sha256_before']==r['input_sha256_after'] for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:5]) and before==after and overlay==overlayafter)
v=dict(sources=ours,compatibility_ports={},profile_dependency={},fresh_source_count=5,own_source_count=5,all_public_count=len(queries),public_counts={n:len(c) for n,c in census.items()},compiled_declaration_count=len(compiled),source_private_helper_counts={n:sum(d['private'] for d in ds) for n,ds in sourcecensus.items()},all_public_queries=queries,nonpublic_count=len(nonpublic),source_public_inventory_matches_compiled=True,runs=runs,axioms=sorted({a for aa in bydecl.values() for a in aa}),actual_header_source_count=len(resolved),actual_loaded_module_count=len(loaded),implicit_Init_included=True,tracked_hash_count=len(before),hashes_unchanged=before==after,loader_overlay_unchanged=overlay==overlayafter,loader_sidecar_link_count=len(overlay),independent_review=True,author_target_objects_loaded=False,accepted_closures=[rel(F/'verification.json'),rel(T/'verification.json'),rel(S/'verification.json')],cache_mode_counts=dict(modes),reference_prerequisites_freshly_rebuilt=0,sign_only_child_replacement_checked=True,original_explicit_parent_tubes_checked=True,full_closed_normal_disk_and_longitude_checked=True,parent_fixed_pointwise=True,inverse_checked=True,nonzero_two_parent_child_case_checked=True,two_level_one_kink_original_marked_pair_checked=True,arbitrary_count_standard_producer_conditional=True,older_raw_parent_tubes_identified=False,arbitrary_parent_standardness_proved=False,infinite_Casson_handles_proved=False,full_original_theorem_proved=False,toolchain=version,scope='independent five complete original sources; exact accepted finite fresh4-r3 complete overlay reused, including torus r4 and StandardMarkedBall',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
v['pass']=passed;save('verification.json',v);print('FINAL INDEPENDENT',passed,flush=True)
raise SystemExit(0 if passed else 1)
