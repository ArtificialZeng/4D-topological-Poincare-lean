"""Independent fresh gate: two actual producers and four complete universe-compatibility modules.
All six target objects excluded from fallback; unchanged old references/packages reused with real hashes.
"""
from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
PEER=Path(__file__).resolve().parent;W=PEER.with_name('proper_morse_handle_charts');ROOT=W.parents[2];EV=PEER/'evidence';OBJ=EV/'objects'
authorfile=W/'evidence/verification.json';author=json.loads(authorfile.read_text());assert author['pass'] and author['source_count']==6
EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
rel=lambda p:str(p.relative_to(ROOT))
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
order=json.loads((W/'source-order.json').read_text());names=list(order);sources=[ROOT/order[n] for n in names];freeze=json.loads((W/'source-freeze.json').read_text());assert {rel(p):sha(p) for p in sources}==freeze;assert author['sources']==freeze
cfgfile=W/'environment.json';cfg=json.loads(cfgfile.read_text());TOOL=Path(cfg['tool']);refobj=W/'reference-objects';base=[b for b in cfg['LEAN_PATH'].split(os.pathsep) if Path(b).resolve() not in {(W/'objects').resolve(),refobj.resolve()}]
fragments=[Path(*n.split('.')).with_suffix('.olean') for n in names]
assert all(not (Path(b)/f).exists() for b in base for f in fragments), 'new target fallback'
# Hierarchical Lean package roots must be complete. Populate only read-only old
# prerequisite links; no target object exists before the corresponding compile.
skips=[str(f)[:-len('.olean')] for f in fragments];linked=0
for parent,dirs,files in os.walk(refobj,followlinks=False):
 for file in files:
  p=Path(parent)/file;r=p.relative_to(refobj)
  if any(str(r).startswith(s+'.') for s in skips):continue
  if not ('.olean' in file or '.ir' in file):continue
  d=OBJ/r;d.parent.mkdir(parents=True,exist_ok=True);d.symlink_to(p.resolve());linked+=1
assert all(not (OBJ/f).exists() for f in fragments)
search=list(map(Path,cfg['source_search_paths']));sp=importlib.util.spec_from_file_location('morse_handle_author_parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser);clean=parser.without_comments
resolved={}
def imports(p):
 out=[];prelude=False
 for raw in clean(p.read_text()).splitlines():
  line=raw.strip()
  if not line or line=='module':continue
  if line=='prelude':prelude=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  out+=m[1].split()
 if not prelude and 'Init' not in out:out.insert(0,'Init')
 return out
def visit(n):
 if n in resolved:return
 f=Path(*n.split('.')).with_suffix('.lean');p=next((s/f for s in search if (s/f).is_file()),None);assert p,('source missing',n);resolved[n]=p.resolve()
 for m in imports(p):visit(m)
for n in names:visit(n)
assert all(resolved[n]==p.resolve() for n,p in zip(names,sources))
tracked=set(resolved.values());cache={};research={};reviewfiles=set();plan=json.loads((W/'reference-build-plan.json').read_text())
for row in json.loads((PEER/'independent-port-diff-review.json').read_text()):
 old=ROOT/row['original'];new=ROOT/row['selected'];assert sha(old)==row['original_sha256'] and sha(new)==row['selected_sha256'];tracked.add(old)
cp=json.loads((W/'compat-provenance.json').read_text());assert sha(Path(cp['original']))==cp['original_sha256'] and sha(Path(cp['selected_readonly_compatibility_source']))==cp['selected_sha256'];tracked.add(Path(cp['original']))
for n,p in sorted(resolved.items()):
 if n in names:continue
 f=Path(*n.split('.')).with_suffix('.olean');logical=next((b/f for b in [OBJ]+list(map(Path,base)) if (b/f).is_file()),None);assert logical,('old object missing',n);physical=logical.resolve();entry=dict(source=rel(p),source_sha256=sha(p),selected_path=rel(logical),physical_path=rel(physical),sha256=sha(physical))
 if physical.is_relative_to(refobj):
  assert n in plan['sources'] and p==Path(plan['sources'][n]).resolve(),('reference source mismatch',n)
  entry['provenance_kind']='necessary reference whole-source build in this new directory'
  log=W/'reference-logs'/(n+'.log');assert log.is_file() and 'error:' not in log.read_text();tracked.add(log)
 elif '/research/' in str(physical):
  assert '/evidence/objects/' in str(physical),('unreviewed research object',n,physical)
  peer=Path(str(physical).split('/evidence/objects/')[0]);vf=peer/'evidence/verification.json';v=json.loads(vf.read_text());assert v['pass'] and (peer/'REPORT.md').exists();assert v['sources'][rel(p)]==sha(p),('accepted source mismatch',n,p)
  entry['accepted_independent_evidence']=rel(vf);reviewfiles|={vf,peer/'REPORT.md'};research[n]=entry
 artifacts=sorted(set([physical]+list(physical.parent.glob(physical.name+'.*'))+list(physical.parent.glob(physical.stem+'.ir*'))));entry['artifacts']={rel(a):sha(a) for a in artifacts};tracked.update(artifacts);cache[n]=entry
save('cache-provenance.json',cache);save('accepted-research-provenance.json',research);save('resolved-header-sources.json',{n:rel(p) for n,p in sorted(resolved.items())})
for p in sources:assert not re.search(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b',clean(p.read_text())),p
# The semantic compiled census also includes constructors, projections, named
# instances and generated congruence lemmas of the complete compatibility files.
probe=EV/'DeclarationInventory.lean';probe.write_text('import ActualMorseHandleCharts\nopen Lean Elab Command in\nrun_cmd do\n  let env ← getEnv\n  let targets : Array Name := #['+', '.join('`'+n for n in names)+']\n  for (n, _) in env.constants.toList do\n    if let some idx := env.getModuleIdxFor? n then\n      let m := env.header.moduleNames[idx.toNat]!\n      if targets.contains m then\n        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}"\n')
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=os.pathsep.join([str(OBJ)]+base);save('environment.json',dict(LEAN_PATH=env['LEAN_PATH'],tool=str(TOOL),source_search_paths=list(map(str,search)),new_source_fallbacks=[],readonly_old_prerequisite_links=linked))
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry']+[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (d/n).is_file():tracked.add((d/n).resolve())
tracked.update(reviewfiles|{Path(__file__).resolve(),TOOL,cfgfile,W/'source-freeze.json',W/'source-order.json',authorfile,W/'verify.py',PEER/'independent-port-diff-review.json',W/'reference-build-plan.json',W/'reference-cache-manifest.json',W/'build_references.py',W/'reference-build-runs.json',W/'compat-provenance.json',W/'universe-port-provenance.json',W/'ported/LICENSE',probe,ROOT/'research/build435stable/verify-current.py',EV/'environment.json',EV/'cache-provenance.json',EV/'accepted-research-provenance.json',EV/'resolved-header-sources.json'})
tracked.update(W.glob('*-universe.diff'))
hashes=lambda:{rel(p):sha(p) for p in sorted(tracked)}
before=hashes();save('hashes-before.json',before);print('fresh6',len(resolved),'headers',len(cache),'oldobjects',len(research),'acceptedresearch',len(before),'hashes',flush=True)
runs=[]
def run(p,out=None):
 cmd=[str(TOOL),'-DmaxHeartbeats=4000000','--root='+str(W/'ported' if p.is_relative_to(W/'ported') else p.parent),str(p)]+(['-o',str(out)] if out else []);t=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,capture_output=True,text=True);log=r.stdout+r.stderr;stage=next((n for n,q in zip(names,sources) if p==q),p.stem);(EV/(stage+'.log')).write_text(log);runs.append(dict(stage=stage,command=cmd,exit_code=r.returncode,warnings=log.count('warning:'),diagnostic_bytes=len(log.encode()),seconds=round(time.monotonic()-t,3)));save('runs.json',runs);print(stage,r.returncode,len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);raise SystemExit(r.returncode)
 return log
for n,p in zip(names,sources):
 out=OBJ/Path(*n.split('.')).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True);run(p,out)
compiled=[];public=[]
for line in run(probe).splitlines():
 if not line.startswith('DECL\t'):continue
 _,m,n,internal,priv=line.split('\t');compiled.append(dict(module=m,name=n,internal=internal,private=priv))
 if internal==priv=='false':public.append(n)
assert len(public)==len(set(public));public.sort();save('compiled-declarations.json',compiled);assert len(public)==author['public_count'] and set(public)==set(author['all_public_queries'])
audit=EV/'AxiomAudit.lean';audit.write_text('import ActualMorseHandleCharts\n'+''.join('#print axioms '+n+'\n' for n in public));log=run(audit);reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M);by={n:sorted(x.strip() for x in a.split(',') if x.strip()) for n,a in re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log,re.M)};by.update({n:[] for n in re.findall(r"^'([^']+)' does not depend on any axioms",log,re.M)});save('axioms-by-declaration.json',by)
after=hashes();save('hashes-after.json',after);newobj={rel(OBJ/Path(*n.split('.')).with_suffix('.olean')):sha(OBJ/Path(*n.split('.')).with_suffix('.olean')) for n in names};save('fresh-object-hashes.json',newobj);counts={n:sum(c['module']==n and c['internal']==c['private']=='false' for c in compiled) for n in names};passed=len(runs)==8 and all(r['exit_code']==r['warnings']==0 for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:6]) and reported==public and all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in by.values()) and before==after
v=dict(source_count=6,new_mathematical_source_count=2,complete_universe_compatibility_source_count=4,sources=freeze,source_order=order,compiled_public_count_by_module=counts,public_count=len(public),all_public_queries=public,axioms_by_declaration=by,runs=runs,actual_header_count=len(resolved),implicit_Init_included=True,reused_old_object_count=len(cache),accepted_independent_research_cache_count=len(research),tracked_hash_count=len(before),hashes_unchanged=before==after,new_target_objects_rebuilt_from_absent=True,author_new_object_fallbacks=[],references_rebuilt_during_this_gate=False,prior_reference_builds_reused_readonly=True,independent_review=True,same_actual_controlled_witness_preserved=True,boundaryless_W_assumed=False,handle_attachment_or_product_proved=False,full_original_theorem_proved=False,toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat());v['pass']=passed;save('verification.json',v);print('FINAL',passed,'public',len(public),counts,flush=True);raise SystemExit(0 if passed else 1)
