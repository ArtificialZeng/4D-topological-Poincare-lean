"""Independent fresh complete builds, compiled ownership census, all-public axioms.
Existing dependencies are read-only pinned libraries or accepted independent builds.
"""
from pathlib import Path
import datetime,hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
PEER=Path(__file__).resolve().parent;W=PEER.with_name('proper_controlled_morse_levels');ROOT=W.parents[2];EV=PEER/'evidence';OBJ=EV/'objects'
authorfile=W/'evidence/verification.json';author=json.loads(authorfile.read_text());assert author['pass'] and author['source_count']==2 and author['public_count']==5
EV.mkdir(exist_ok=True);assert not OBJ.exists();OBJ.mkdir()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
rel=lambda p:str(p.relative_to(ROOT))
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
freeze=W/'source-freeze.json';expected=json.loads(freeze.read_text());sources=[ROOT/n for n in expected];names=[p.stem for p in sources]
assert names==['ControlledMorseLevels','ActualControlledMorseLevels']
assert all(sha(p)==expected[rel(p)] for p in sources)
assert author['sources']==expected
cfgfile=W/'environment.json';cfg=json.loads(cfgfile.read_text());TOOL=Path(cfg['tool'])
base=[Path(p) for p in cfg['LEAN_PATH'].split(':') if Path(p).resolve()!=(W/'objects').resolve()]
assert all(not (p/(n+'.olean')).exists() for p in base for n in names)
assert not cfg.get('provisional_vertical_author_cache',True)
search=list(map(Path,cfg['source_search_paths']));assert search[0]==W
parserfile=ROOT/'research/build435stable/verify-current.py'
sp=importlib.util.spec_from_file_location('headers_only',parserfile);parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser);clean=parser.without_comments
resolved={}
def visit(n):
 if n in resolved:return
 q=Path(*n.split('.')).with_suffix('.lean');p=next((s/q for s in search if (s/q).is_file()),None);assert p,('Missing source',n)
 resolved[n]=p.resolve();deps=[];prelude=False
 for line in clean(p.read_text()).splitlines():
  line=line.strip()
  if not line or line=='module':continue
  if line=='prelude':prelude=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  deps+=m[1].split()
 if not prelude:deps.insert(0,'Init')
 for d in dict.fromkeys(deps):visit(d)
for n in names:visit(n)
tracked=set(resolved.values());cache={};reviewfiles=set();research={}
for n,p in sorted(resolved.items()):
 if n in names:continue
 q=Path(*n.split('.')).with_suffix('.olean');logical=next((s/q for s in base if (s/q).is_file()),None);assert logical,('Missing object',n);obj=logical.resolve()
 row=dict(source=rel(p),source_sha256=sha(p),selected_path=rel(logical),physical_path=rel(obj),sha256=sha(obj))
 if obj.is_relative_to(ROOT/'research'):
  assert '/evidence/objects/' in str(obj),('Unreviewed object',obj)
  peer=Path(str(obj).split('/evidence/objects/')[0]);assert peer.name.endswith('_peer_review'),peer
  vf=peer/'evidence/verification.json';v=json.loads(vf.read_text());report=peer/'REPORT.md'
  assert v['pass'] and report.is_file(),peer
  assert v['sources'][rel(p)]==sha(p),('Source provenance',n,p)
  run=next((r for r in v['runs'] if len(r.get('command',[]))>=2 and r['command'][-2]=='-o' and Path(r['command'][-1]).resolve()==obj),None)
  assert run and run['exit_code']==0 and run.get('warnings',0)==0 and run.get('diagnostic_bytes',0)==0,('Build provenance',n)
  row['accepted_independent_evidence']=rel(vf);research[n]=row;reviewfiles|={vf,report}
 artifacts=sorted(set([obj]+list(obj.parent.glob(obj.name+'.*'))+list(obj.parent.glob(obj.stem+'.ir*'))));tracked.update(artifacts);row['artifacts']={rel(a):sha(a) for a in artifacts};cache[n]=row
save('cache-provenance.json',cache);save('resolved-header-sources.json',{n:rel(p) for n,p in sorted(resolved.items())});save('accepted-research-provenance.json',research)
for p in sources:
 assert not re.search(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b',clean(p.read_text()))
probe=EV/'DeclarationInventory.lean'
probe.write_text('import ActualControlledMorseLevels\nopen Lean Elab Command in\nrun_cmd do\n  let env ← getEnv\n  for (n, _) in env.constants.toList do\n    if let some idx := env.getModuleIdxFor? n then\n      if env.header.moduleNames[idx.toNat]! == `ControlledMorseLevels || env.header.moduleNames[idx.toNat]! == `ActualControlledMorseLevels then\n        liftIO <| IO.println s!"DECL\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}"\n')
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=':'.join([str(OBJ)]+list(map(str,base)));save('environment.json',dict(LEAN_PATH=env['LEAN_PATH'],source_search_paths=list(map(str,search)),tool=str(TOOL),source_object_fallbacks=[]))
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry']+[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (d/n).is_file():tracked.add((d/n).resolve())
tracked.update(reviewfiles|{Path(__file__).resolve(),TOOL,cfgfile,freeze,authorfile,W/'verify.py',W/'REPORT.md',W/'HANDOFF.md',W/'FINAL_ARTIFACT_FREEZE.json',PEER/'REVIEW_FREEZE.json',probe,parserfile,EV/'environment.json',EV/'cache-provenance.json',EV/'resolved-header-sources.json',EV/'accepted-research-provenance.json'})
hashes=lambda:{rel(p):sha(p) for p in sorted(tracked)}
before=hashes();save('hashes-before.json',before);print('fresh2',len(resolved),'headers',len(cache),'oldobjects',len(research),'acceptedresearch',len(before),'hashes',flush=True)
runs=[]
def run(p,out=None):
 cmd=[str(TOOL),'--root='+str(p.parent),str(p)]+(['-o',str(out)] if out else []);t=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,capture_output=True,text=True);log=r.stdout+r.stderr;(EV/(p.stem+'.log')).write_text(log);row=dict(stage=p.stem,command=cmd,exit_code=r.returncode,warnings=log.count('warning:'),diagnostic_bytes=len(log.encode()),seconds=round(time.monotonic()-t,3));runs.append(row);save('runs.json',runs);print(p.stem,r.returncode,len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);raise SystemExit(r.returncode)
 return log
for p in sources:run(p,OBJ/(p.stem+'.olean'))
compiled=[];actual=[]
for line in run(probe).splitlines():
 if line.startswith('DECL\t'):
  _,n,internal,priv=line.split('\t');compiled.append(dict(name=n,internal=internal,private=priv))
  if internal==priv=='false':actual.append(n)
actual.sort();assert len(actual)==5 and {'Poincare4D.ControlledMorseLevels.exists_controlled_sublevel_exhaustion','Poincare4D.ControlledMorseLevels.exists_capped_common_regular_controlled_levels','Poincare4D.ControlledMorseLevels.exists_actual_controlled_morse_sublevels'}<=set(actual),actual
save('compiled-declarations.json',compiled)
audit=EV/'AxiomAudit.lean';audit.write_text('import ActualControlledMorseLevels\n'+''.join('#print axioms '+n+'\n' for n in actual));auditsha=sha(audit);log=run(audit)
blocks=re.findall(r"^'([^']+)' (depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)",log,re.M)
by={n:sorted(a.strip() for a in re.search(r'\[([^\]]*)\]',s)[1].split(',') if a.strip()) if '[' in s else [] for n,s in blocks};save('axioms-by-declaration.json',by)
after=hashes();save('hashes-after.json',after)
passed=all(r['exit_code']==0 and r['warnings']==0 for r in runs) and all(r['diagnostic_bytes']==0 for r in runs[:2]) and list(by)==actual and all(set(a)<={'Classical.choice','Quot.sound','propext'} for a in by.values()) and before==after and sha(audit)==auditsha
v=dict(pass_=passed,sources=expected,source_count=2,public_count=len(actual),all_public_queries=actual,axioms_by_declaration=by,runs=runs,actual_header_count=len(resolved),implicit_Init_included=True,reused_old_object_count=len(cache),accepted_independent_research_cache_count=len(research),tracked_hash_count=len(before),hashes_unchanged=before==after,source_object_fallbacks=[],independent_review=True,same_W_global_Morse_proved=True,same_g_common_regular_controlled_sublevels_proved=True,common_regular_sequence_assumed=False,capped_W_boundaryless_assumed=False,same_U_W_one_witness=True,both_complete_end_Morse_proved=True,compatible_puncture_smoothing_explicit_input=True,full_original_theorem_proved=False,toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat());v['pass']=v.pop('pass_');save('verification.json',v);save('fresh-object-hashes.json',{rel(p):sha(p) for p in OBJ.rglob('*') if p.is_file()});print('FINAL',passed,flush=True);raise SystemExit(0 if passed else 1)
