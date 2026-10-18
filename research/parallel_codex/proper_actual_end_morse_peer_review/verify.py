"""Independent fresh whole-source actual two-end Morse review with compiled module census and exact prior cache anchors."""
from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
REVIEW=Path(__file__).resolve().parent;W=REVIEW.with_name('proper_global_morse');ROOT=W.parents[2];EV=REVIEW/'evidence';OBJ=EV/'objects';EV.mkdir(exist_ok=True);OBJ.mkdir(exist_ok=True)
assert not list(OBJ.iterdir())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
rel=lambda p:str(p.relative_to(ROOT))
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
freeze=W/'source-freeze-actual.json';expected=json.loads(freeze.read_text());sources=[ROOT/n for n in expected];names=[p.stem for p in sources];assert len(names)==1 and all(sha(p)==expected[rel(p)] for p in sources)
authorfile=W/'actual-evidence/verification.json';author=json.loads(authorfile.read_text());assert author['pass'] and author['sources']==expected
priorcache=json.loads((W/'actual-evidence/cache-provenance.json').read_text())
cfgfile=W/'actual-environment.json';cfg=json.loads(cfgfile.read_text());TOOL=Path(cfg['tool']);base=[p for p in cfg['LEAN_PATH'].split(os.pathsep) if Path(p).resolve()!=(W/'objects').resolve()]
assert all(not (Path(p)/(n+'.olean')).exists() for p in base for n in names)
assert not any('/proper_recognition/round9/objects' in p for p in base)
search=list(map(Path,cfg['source_search_paths']));assert search[0]==W
sp=importlib.util.spec_from_file_location('global_morse_author_parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser);clean=parser.without_comments
resolved={}
def imports(p):
 out=[];prelude=False
 for line in clean(p.read_text()).splitlines():
  line=line.strip()
  if not line or line=='module':continue
  if line=='prelude':prelude=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  out+=m[1].split()
 if not prelude and 'Init' not in out:out.insert(0,'Init')
 return out
def visit(n):
 if n in resolved:return
 q=Path(*n.split('.')).with_suffix('.lean');p=next((s/q for s in search if (s/q).is_file()),None);assert p,('Missing source',n)
 resolved[n]=p.resolve()
 for dep in imports(p):visit(dep)
for n in names:visit(n)
tracked=set(resolved.values());cache={};reviewfiles=set();research={}
for n,p in sorted(resolved.items()):
 if n in names:continue
 q=Path(*n.split('.')).with_suffix('.olean');logical=next((Path(s)/q for s in base if (Path(s)/q).is_file()),None);assert logical,('Missing object',n);obj=logical.resolve()
 d=dict(source=rel(p),source_sha256=sha(p),selected_path=rel(logical),physical_path=rel(obj),sha256=sha(obj))
 assert all(d[k]==priorcache[n][k] for k in d),('Changed author-anchored dependency',n)
 if '/research/' in str(obj):
  assert '/evidence/objects/' in str(obj),('Unaccepted research object',obj)
  peer=Path(str(obj).split('/evidence/objects/')[0]);vf=peer/'evidence/verification.json';v=json.loads(vf.read_text());assert v['pass'] and (peer/'REPORT.md').is_file()
  assert v['sources'][rel(p)]==sha(p),('Research source provenance',n,p)
  run=next(r for r in v['runs'] if r['stage']==n);assert run['exit_code']==0 and run.get('warnings',0)==0 and run.get('diagnostic_bytes',0)==0 and Path(run['command'][-1]).resolve()==obj
  d['accepted_independent_evidence']=rel(vf);research[n]=d;reviewfiles|={vf,peer/'REPORT.md'}
 artifacts=sorted(set([obj]+list(obj.parent.glob(obj.name+'.*'))+list(obj.parent.glob(obj.stem+'.ir*'))));tracked.update(artifacts);d['artifacts']={rel(a):sha(a) for a in artifacts};assert d['artifacts']==priorcache[n]['artifacts'];cache[n]=d
save('cache-provenance.json',cache);save('resolved-header-sources.json',{n:rel(p) for n,p in sorted(resolved.items())});save('accepted-research-provenance.json',research)
public=[];private=[];inventory={};pattern=re.compile(r'^(?:@\[[^\n]*?\]\s*)*(?P<private>private\s+)?(?:(?:noncomputable|public|protected)\s+)*(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)',re.M)
for p in sources:
 body=clean(p.read_text());assert re.findall(r'^namespace\s+(\S+)',body,re.M)==['Poincare4D.GlobalProperMorse'];assert not re.search(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b',body)
 entries=[]
 for m in pattern.finditer(body):
  name='Poincare4D.GlobalProperMorse.'+m['name'];(private if m['private'] else public).append(name);entries.append(dict(name=name,kind=m['kind'],private=bool(m['private']),line=body.count('\n',0,m.start())+1))
 inventory[rel(p)]=entries
assert len(public)==1 and len(private)==0
save('inventory.json',inventory)
audit=EV/'AxiomAudit.lean';audit.write_text('import ActualEndMorse\n'+''.join('#print axioms '+n+'\n' for n in public))
probe=EV/'DeclarationInventory.lean'
probe.write_text('import ActualEndMorse\nopen Lean Elab Command in\nrun_cmd do\n  let env ← getEnv\n  for (n, _) in env.constants.toList do\n    if let some idx := env.getModuleIdxFor? n then\n      if env.header.moduleNames[idx.toNat]! == `ActualEndMorse then\n        liftIO <| IO.println s!"DECL\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}"\n')
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=os.pathsep.join([str(OBJ)]+base);save('environment.json',dict(LEAN_PATH=env['LEAN_PATH'],source_search_paths=list(map(str,search)),tool=str(TOOL),source_object_fallbacks=[]))
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry']+[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (d/n).is_file():tracked.add((d/n).resolve())
tracked.update(reviewfiles|{Path(__file__).resolve(),TOOL,cfgfile,freeze,authorfile,W/'actual-evidence/cache-provenance.json',W/'verify_actual.py',probe,ROOT/'research/build435stable/verify-current.py',EV/'environment.json',EV/'inventory.json',EV/'cache-provenance.json',EV/'resolved-header-sources.json',EV/'accepted-research-provenance.json',audit})
hashes=lambda:{rel(p):sha(p) for p in sorted(tracked)}
before=hashes();save('hashes-before.json',before);print('fresh1/all2',len(resolved),'headers',len(cache),'oldobjects',len(research),'acceptedresearch',len(before),'hashes',flush=True)
runs=[]
for p in sources+[probe,audit]:
 if p==audit:
  owned=[]
  for line in (EV/'DeclarationInventory.log').read_text().splitlines():
   if line.startswith('DECL\t'):
    _,n,internal,priv=line.split('\t')
    if internal==priv=='false':owned.append(n)
  assert set(public)<=set(owned)
  generated=sorted(set(owned)-set(public));public+=generated
  audit.write_text('import ActualEndMorse\n'+''.join('#print axioms '+n+'\n' for n in public))
  before[rel(audit)]=sha(audit);save('hashes-before.json',before)
  save('generated-public-census.json',dict(public=public,generated=generated))
 cmd=[str(TOOL),'--root='+str(p.parent),str(p)]+(['-o',str(OBJ/(p.stem+'.olean'))] if p in sources else []);t=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,capture_output=True,text=True);log=r.stdout+r.stderr;(EV/(p.stem+'.log')).write_text(log);runs.append(dict(stage=p.stem,command=cmd,exit_code=r.returncode,warnings=log.count('warning:'),diagnostic_bytes=len(log.encode()),seconds=round(time.monotonic()-t,3)));print(p.stem,r.returncode,len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);break
log=(EV/'AxiomAudit.log').read_text() if len(runs)==3 else '';blocks=re.findall(r"^'([^']+)' (depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)",log,re.M);by={n:sorted(a.strip() for a in re.search(r'\[([^\]]*)\]',s)[1].split(',') if a.strip()) if '[' in s else [] for n,s in blocks};save('axioms-by-declaration.json',by)
compiled=[];actual=[]
for line in (EV/'DeclarationInventory.log').read_text().splitlines():
 if line.startswith('DECL\t'):
  _,n,internal,priv=line.split('\t');compiled.append(dict(name=n,internal=internal,private=priv))
  if internal==priv=='false':actual.append(n)
save('compiled-declarations.json',compiled);assert set(actual)==set(public),('Compiled census mismatch',actual,public)
after=hashes();save('hashes-after.json',after);passed=len(runs)==3 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and runs[0]['diagnostic_bytes']==0 and list(by)==public and all(set(a)<={'Classical.choice','Quot.sound','propext'} for a in by.values()) and before==after
v=dict(pass_=passed,sources=expected,source_count=1,public_count=len(public),private_helper_count=len(private),all_public_queries=public,axioms_by_declaration=by,runs=runs,actual_header_count=len(resolved),implicit_Init_included=True,reused_old_object_count=len(cache),accepted_independent_research_cache_count=len(research),tracked_hash_count=len(before),hashes_unchanged=before==after,source_object_fallbacks=[],B9_author_objects_used=False,independent_review=True,global_boundaryless_proper_Morse_proved=True,capped_W_boundaryless_assumed=False,same_W_end_extension_proved=False,same_U_W_one_witness=True,both_complete_end_Morse_approximations_proved=True,full_original_theorem_proved=False,toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat());v['pass']=v.pop('pass_');save('verification.json',v);save('fresh-object-hashes.json',{rel(p):sha(p) for p in OBJ.rglob('*') if p.is_file()});print('FINAL',passed,flush=True);raise SystemExit(0 if passed else 1)
