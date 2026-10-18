"""Independent fresh whole-source cube deformation review; no canonical writes."""
from pathlib import Path
import datetime,hashlib,json,os,re,subprocess,time
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
EK=HERE.parent
AUTHOR=ROOT/'research/terminal_codex_wave_20261018/periodic_lift'
SOURCE=AUTHOR/'OriginalCubeDeformation.lean'
EXPECTED='cbff4b11231fa3b3fa9a7c1086ce81c611ad1b192ae130faf83a4c26a85b5cc3'
ALEX=EK/'alexander-independent'
ORIGINAL=EK/'original-local-independent'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
MODULE='OriginalCubeDeformation'
AUDIT='IndependentOwnershipAudit'
OBJECTS=HERE/'objects'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(name,value):(HERE/name).write_text(json.dumps(value,indent=2,ensure_ascii=False)+'\n')
def load(path):return json.loads(Path(path).read_text())
def rel(path):return str(Path(path).relative_to(ROOT))
def clean(text):
 out=[];i=0;depth=0
 while i<len(text):
  if text.startswith('/-',i):depth+=1;i+=2
  elif depth and text.startswith('-/',i):depth-=1;i+=2
  elif depth:i+=1
  elif text.startswith('--',i):
   j=text.find('\n',i);i=len(text) if j<0 else j;out.append('\n')
  else:out.append(text[i]);i+=1
 return ''.join(out)
def imports(path):
 result=[];prelude=False
 for line in clean(path.read_text()).splitlines():
  line=line.strip()
  if not line or line=='module':continue
  if line=='prelude':prelude=True;continue
  match=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not match:break
  result.extend(match[1].split())
 if not prelude and 'Init' not in result:result.insert(0,'Init')
 return result

def main():
 assert not OBJECTS.exists(), 'Must start with absent independent outputs'
 OBJECTS.mkdir()
 assert sha(SOURCE)==EXPECTED
 assert not re.search(r'\b(sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b',clean(SOURCE.read_text()))
 author=load(AUTHOR/'verification-004.json')
 assert author['status']=='complete' and author['source_sha256']==EXPECTED
 assert author['axiom_census']['all_pass'] and author['axiom_census']['declaration_count']==64
 controls=[SOURCE,AUTHOR/'verification-004.json',AUTHOR/'HANDOFF-004.md',AUTHOR/'resume-004/environment.json',Path(__file__)]
 sourcefreeze={rel(path):sha(path) for path in controls};save('SOURCE_FREEZE.json',sourcefreeze)
 tracked=set(controls+[HERE/'SOURCE_FREEZE.json',TOOL])
 av=load(ALEX/'verification.json');ov=load(ORIGINAL/'verification.json')
 assert sha(ALEX/'verification.json')=='ccbeb7144aaf1d4fb6fa215441fb59f8747f8ea0875cae35b5bd3c253998cbe5'
 assert sha(ORIGINAL/'verification.json')=='65f19f86bb9a3de572b8c0dce341663cff46f1de732a207aae794633ae99e858'
 assert av['pass'] and ov['pass'] and av['independent_mathematical_review']
 af=load(ALEX/'FINAL_REVIEW_FREEZE.json');of=load(ORIGINAL/'FINAL_FREEZE.json')
 assert af['pass'] and af['verification_sha256']==sha(ALEX/'verification.json')
 assert of['pass'] and of['verification_sha256']==sha(ORIGINAL/'verification.json')
 for directory,freeze in [(ALEX,af),(ORIGINAL,of)]:
  for name,record in freeze['artifacts'].items():
   path=directory/name
   assert sha(path)==record['sha256'],path
   tracked.add(path)
  tracked.add(directory/('FINAL_REVIEW_FREEZE.json' if directory==ALEX else 'FINAL_FREEZE.json'))
 provenance=load(ALEX/'PREREQUISITE_PROVENANCE.json')
 assert provenance['prior_verification_sha256']==sha(ORIGINAL/'verification.json')
 assert provenance['prior_freeze_sha256']==sha(ORIGINAL/'FINAL_FREEZE.json')
 assert len(provenance['records'])==21
 for name,record in provenance['records'].items():
  assert sha(ROOT/record['source'])==record['sha256']
  obj=record['object'];assert sha(obj['resolved_path'])==obj['sha256']
 for receiptname,verification in [('alexander-root-acceptance.json',ALEX/'verification.json'),('original-local-root-acceptance.json',ORIGINAL/'verification.json')]:
  p=EK/receiptname;r=load(p)
  assert r['pass'] and r['independent_verification_sha256']==sha(verification)
  tracked.add(p)
 cfg=load(ALEX/'environment.json')
 loader=list(map(Path,cfg['LEAN_PATH'].split(':')))
 assert loader[:2]==[ALEX/'objects',ORIGINAL/'objects']
 assert all(not p.is_relative_to(AUTHOR) for p in loader)
 assert all(not (p/(MODULE+'.olean')).exists() for p in loader)
 native=loader[2:];assert all(not p.is_relative_to(ROOT/'research') for p in native)
 oldheaders={n:ROOT/p for n,p in load(ALEX/'real-headers.json').items()}
 oldloader=load(ALEX/'actual-loader.json')
 oldcache=load(ALEX/'cache-reuse.json')
 oldhashes=load(ALEX/'hashes-before.json')
 researchsources={**{n:dict(source=r['source'],sha256=r['sha256']) for n,r in provenance['records'].items()},**av['sources']}
 assert len(researchsources)==23
 for n,r in researchsources.items():assert sha(ROOT/r['source'])==r['sha256']
 audit=HERE/(AUDIT+'.lean')
 audit.write_text('''import OriginalCubeDeformation
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut found := 0
  let permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for owner in env.header.moduleNames do
      IO.println s!"LOAD\\t{owner}\\t{← findOLean owner}"
  for (name, info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[index.toNat]!
      if owner == `OriginalCubeDeformation then
        let axioms ← collectAxioms name
        unless axioms.all permitted.contains do
          throwError "Nonstandard axioms for {name}: {axioms}"
        if info.isAxiom then throwError "Own axiom {name}"
        if info.isUnsafe || info.isPartial then throwError "Unsafe/partial declaration {name}"
        if (Lean.Compiler.getImplementedBy? env name).isSome then throwError "implemented_by {name}"
        found := found + 1
        liftIO <| IO.println s!"OWNED\\t{owner}\\t{name}\\t{isPrivateName name}\\t{name.isInternalDetail}\\t{axioms}"
  if found == 0 then throwError "Empty target audit"
  liftIO <| IO.println s!"TOTAL\\t{found}"
#check EdwardsKirbyPeriodization.exists_original_cube_deformation
''')
 tracked.add(audit)
 roots=[AUTHOR,HERE]+list(map(Path,cfg['source_search_paths']))
 resolved={}
 def visit(name):
  if name in resolved:return
  if name==MODULE:path=SOURCE
  elif name==AUDIT:path=audit
  elif name in oldheaders:path=oldheaders[name]
  else:
   fragment=Path(*name.split('.')).with_suffix('.lean')
   path=next((p/fragment for p in roots if (p/fragment).is_file()),None)
   assert path,('Missing actual source',name)
  resolved[name]=path.resolve()
  for dep in imports(path):visit(dep)
 visit(AUDIT)
 cache={};research={};prior_native=0;additional_native=0
 for name,path in sorted(resolved.items()):
  tracked.add(path)
  if name in [MODULE,AUDIT]:continue
  fragment=Path(*name.split('.')).with_suffix('.olean')
  obj=next((p/fragment for p in loader if (p/fragment).is_file()),None)
  assert obj,('Missing native/research object',name)
  physical=obj.resolve();sourcehash=sha(path);objecthash=sha(physical)
  origin='Additional configured native dependency, reused readonly'
  if name in oldloader:
   expected=oldloader[name]
   assert physical==Path(expected['resolved_path']) and objecthash==expected['sha256'],(name,'accepted object mismatch')
   assert oldheaders[name].resolve()==path
   assert oldhashes[rel(path)]==sourcehash,(name,'accepted source mismatch')
   origin='Exact source/object from accepted Alexander independent closure'
   if name not in researchsources:prior_native+=1
  else:
   assert not path.is_relative_to(ROOT/'research') and not physical.is_relative_to(ROOT/'research'),(name,'unaccepted research dependency')
   additional_native+=1
  if name in researchsources:
   expected=researchsources[name]
   assert path==(ROOT/expected['source']).resolve() and sourcehash==expected['sha256']
   assert physical.is_relative_to(ALEX/'objects') or physical.is_relative_to(ORIGINAL/'objects')
  elif path.is_relative_to(ROOT/'research') or physical.is_relative_to(ROOT/'research'):
   raise AssertionError((name,'Unexpected research dependency'))
  artifacts=sorted({physical,*physical.parent.glob(physical.name+'.*'),*physical.parent.glob(physical.stem+'.ir*'),*physical.parent.glob(physical.stem+'.ilean')})
  artifacthashes={rel(p):sha(p) for p in artifacts if p.is_file()}
  for filename,h in artifacthashes.items():
   if filename in oldhashes:assert oldhashes[filename]==h,(name,filename)
   tracked.add(ROOT/filename)
  record=dict(source=rel(path),source_sha256=sourcehash,selected_path=str(obj),resolved_path=str(physical),sha256=objecthash,artifacts=artifacthashes,provenance=origin)
  cache[name]=record
  if name in researchsources:research[name]=record
 assert set(research)==set(researchsources)
 save('real-headers.json',{n:rel(p) for n,p in resolved.items() if n!=AUDIT})
 save('cache-reuse.json',cache);save('accepted-research-provenance.json',research)
 for directory in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry']+[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
  for filename in ['lean-toolchain','lakefile.toml','lakefile.lean','lake-manifest.json']:
   p=directory/filename
   if p.is_file():tracked.add(p)
 tracked.update([ALEX/'verification.json',ORIGINAL/'verification.json',ALEX/'environment.json'])
 def hashes():return {rel(p):sha(p) for p in sorted(tracked)}
 before=hashes();save('hashes-before.json',before)
 env=os.environ.copy()
 for key in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(key,None)
 env['LEAN_PATH']=':'.join(map(str,[OBJECTS]+loader))
 version=subprocess.check_output([str(TOOL),'--version'],text=True).strip()
 assert version=='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
 save('environment.json',dict(tool=str(TOOL),tool_sha256=sha(TOOL),toolchain=version,cwd=str(ROOT/'stable435/formal'),LEAN_PATH=env['LEAN_PATH'],fresh_modules=[MODULE],author_target_fallbacks=[],research_prerequisite_objects='Accepted independent Alexander2 plus original-local21; reused readonly, not rebuilt'))
 runs=[]
 def compile(name,path,root):
  out=OBJECTS/(name+'.olean');assert not out.exists()
  command=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(root),str(path),'-o',str(out)]
  start=time.monotonic();run=subprocess.run(command,cwd=ROOT/'stable435/formal',env=env,capture_output=True,text=True)
  log=run.stdout+run.stderr;(HERE/(name+'.log')).write_text(log)
  row=dict(stage=name,command=command,exit_code=run.returncode,seconds=round(time.monotonic()-start,3),diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),output_initially_absent=True)
  runs.append(row);save('runs.json',runs);print(name,row['exit_code'],row['diagnostic_bytes'],flush=True)
  assert run.returncode==0 and 'warning:' not in log and 'error:' not in log,log
  if name==MODULE:assert log=='',log
 compile(MODULE,SOURCE,AUTHOR);compile(AUDIT,audit,HERE)
 actual={};rows=[];total=None
 for line in (HERE/(AUDIT+'.log')).read_text().splitlines():
  if line.startswith('LOAD\t'):
   _,name,path=line.split('\t');actual[name]=path
  elif line.startswith('OWNED\t'):
   _,owner,name,private,internal,axes=line.split('\t')
   axioms=[a.strip() for a in axes.removeprefix('#[').removesuffix(']').split(',') if a.strip()]
   assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
   rows.append(dict(module=owner,name=name,private=private=='true',internal=internal=='true',axioms=axioms))
  elif line.startswith('TOTAL\t'):total=int(line.split('\t')[1])
 assert total==len(rows)==len({row['name'] for row in rows})==64
 assert set(actual)==set(resolved)-{AUDIT},('Loader/header mismatch',set(actual)^(set(resolved)-{AUDIT}))
 for name,path in actual.items():
  if name==MODULE:assert Path(path)==OBJECTS/(MODULE+'.olean') and not Path(path).is_symlink()
  else:assert Path(path).resolve()==Path(cache[name]['resolved_path']) and sha(path)==cache[name]['sha256']
 save('actual-loader.json',{n:dict(selected_path=p,resolved_path=str(Path(p).resolve()),sha256=sha(p)) for n,p in actual.items()})
 save('compiled-declarations.json',sorted(rows,key=lambda r:r['name']))
 after=hashes();save('hashes-after.json',after);assert before==after
 result=dict(pass_=True,independent_mathematical_review=True,author_verification=False,source=rel(SOURCE),source_sha256=EXPECTED,fresh_source_count=1,fresh_research_prerequisite_count=0,accepted_research_prerequisite_reuse_count=len(research),fresh_modules=[MODULE],all_compiled_declaration_count=len(rows),compiled_counts={MODULE:len(rows)},private_count=sum(r['private'] for r in rows),internal_count=sum(r['internal'] for r in rows),public_count=sum(not(r['private'] or r['internal']) for r in rows),axioms=sorted({a for r in rows for a in r['axioms']}),all_compiled_private_generated_public_checked=True,whole_source_diagnostics=0,whole_sources_zero_diagnostics=True,all_author_target_fallback_excluded=True,actual_loader_all_fresh_modules_verified=True,actual_header_count=len(actual),reused_old_object_count=len(cache),accepted_prior_native_object_count=prior_native,additional_configured_native_object_count=additional_native,tracked_hash_count=len(before),hashes_unchanged=True,toolchain=version,runs=runs,semantic_defects=[],scope='Independent nonauthor whole-source k=0 review: original Emb4 and full closed source retained; actual compact-open continuous inverse-Alexander composition; actual original-map uniform closeness proves full ambient boundary avoidance; arbitrary open-Q full-time control constructed by compact time and fixed inclusion. Accepted Alexander/original-local23 research dependencies reused readonly with exact source/object/freeze provenance; no author target fallback. Not k=1 spatial relativity, global S2, full E-K, or the original theorem.',original_poincare_formalization_complete=False,spatially_relative_k1_proved=False,global_S2_proved=False,recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
 result['pass']=result.pop('pass_');save('verification.json',result)
 print('INDEPENDENT CUBE PASS',len(rows),'constants;',len(actual),'actual modules;',len(before),'unchanged hashes',flush=True)
if __name__=='__main__':main()
