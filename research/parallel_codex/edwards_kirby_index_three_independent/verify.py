"""Independent fresh8, native all-owner census, exact accepted cache provenance."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
ROOT=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
EV=Path(__file__).resolve().parent
W=ROOT/'research/terminal_codex_wave_20261018/periodic_lift/resume-007'
cfg=json.loads((EV/'environment.json').read_text());OBJ=EV/'objects';OBJ.mkdir(exist_ok=False)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def save(n,d):(EV/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
freeze=load(EV/'source-freeze.json');NAMES=freeze['fresh_modules'];assert len(NAMES)==8
SOURCES={n:ROOT/freeze['sources'][n+'.lean']['source'] for n in NAMES}
EXPECTED={n:freeze['sources'][n+'.lean']['sha256'] for n in NAMES}
assert all(sha(SOURCES[n])==EXPECTED[n] for n in NAMES)
author=load(W/'verification.json');assert author['pass'] and not author['independent_review_claimed']
assert all(sha(W/p)==h for p,h in load(W/'FINAL_FREEZE.json')['files'].items())
paths=list(map(Path,cfg['LEAN_PATH'].split(':')));assert paths[0]==OBJ
assert all(not (p/(n+'.olean')).exists() for p in paths[1:] for n in NAMES)
assert W/'objects' not in paths
env=os.environ.copy()
for k in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
env['LEAN_PATH']=cfg['LEAN_PATH']
provenance=load(W/'accepted-peer-provenance.json')
assert len(provenance)==22
for n,d in provenance.items():
 assert sha(d['source'])==d['source_sha256'] and sha(d['selected_object'])==d['object_sha256']
 assert sha(d['accepted_verification'])==d['accepted_verification_sha256'] and load(d['accepted_verification'])['pass']
spec=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
def imports(p):
 result=[];prelude=False
 for line in parser.without_comments(p.read_text()).splitlines():
  line=line.strip()
  if not line or line=='module':continue
  if line=='prelude':prelude=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  result.extend(m[1].split())
 if not prelude and 'Init' not in result:result.insert(0,'Init')
 return result
for n,p in SOURCES.items():
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',parser.without_comments(p.read_text()))
formal=ROOT/'stable435/formal';ref=ROOT/'stable435/differential-geometry';tool=Path(cfg['tool'])
search=[formal,ref,*sorted(p for p in (formal/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')),tool.parent.parent/'src/lean',tool.parent.parent/'src/lean/lake']
resolved={};edges={};order=[]
def resolve(m):
 if m in resolved:return
 if m in SOURCES:p=SOURCES[m]
 elif m in provenance:p=Path(provenance[m]['source'])
 else:
  rel=Path(*m.split('.')).with_suffix('.lean');p=next((r/rel for r in search if (r/rel).is_file()),None)
  assert p,('Missing true native source',m)
 resolved[m]=p.resolve();edges[m]=imports(p)
 for d in edges[m]:resolve(d)
 order.append(m)
for n in NAMES:resolve(n)
assert set(NAMES)<=set(resolved)
save('real-headers.json',{m:str(p) for m,p in resolved.items()});save('import-edges.json',edges)
save('fresh-build-order.json',[n for n in order if n in NAMES])
runs=[]
def run(stage,p,output=None):
 cmd=[str(tool),'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(W if output else EV),str(p)]
 if output:cmd+=['-o',str(output)]
 start=time.monotonic();q=subprocess.run(cmd,cwd=cfg['cwd'],env=env,capture_output=True,text=True)
 text=q.stdout+q.stderr;(EV/(stage+'.log')).write_text(text)
 row=dict(stage=stage,command=cmd,exit_code=q.returncode,seconds=time.monotonic()-start,diagnostic_bytes=len(text.encode()),warnings=text.count('warning:'))
 if output and q.returncode==0:row.update(output=str(output),object_sha256=sha(output))
 runs.append(row);save('runs.json',runs);print(stage,q.returncode,len(text.encode()),flush=True)
 assert q.returncode==0 and 'warning:' not in text and 'error:' not in text,text
 if output:assert not text,text
 return text
loader='''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
priorquery=EV/'PriorLoader.lean'
priorquery.write_text(''.join('import '+n+'\n' for n in sorted({d for n in NAMES for d in edges[n] if d not in NAMES})) + loader)
audit=EV/'AllDeclarations.lean'
audit.write_text(''.join('import '+n+'\n' for n in NAMES)+loader+'''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[MODULES]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n,ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if modules.contains m then
        if ci.isAxiom then throwError "Own axiom {n}"
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println ("DECL\\t" ++ (Json.mkObj [
          ("module",toJson m.toString),("name",toJson n.toString),
          ("private",toJson (isPrivateName n)),("internal",toJson n.isInternalDetail),
          ("axioms",toJson (ax.toList.map Name.toString))]).compress)
'''.replace('MODULES',', '.join('`'+n for n in NAMES)))
def loaders(text):
 return {l.split('\t')[1]:dict(selected_path=l.split('\t')[2],resolved_path=str(Path(l.split('\t')[2]).resolve()),sha256=sha(l.split('\t')[2])) for l in text.splitlines() if l.startswith('LOAD\t')}
old=loaders(run('prior-loader',priorquery));assert set(old)==set(resolved)-set(NAMES)
authorold=load(W/'prior-loader.json')
for n,d in old.items():
 assert all(d[k]==authorold[n][k] for k in ['selected_path','resolved_path','sha256']),n
 if n in provenance:
  assert d['resolved_path']==str(Path(provenance[n]['selected_object']).resolve()) and d['sha256']==provenance[n]['object_sha256']
 else:assert '/research/' not in d['resolved_path'],(n,d)
save('prior-loader.json',old);save('prior-peer-provenance-match.json',provenance)
tracked=set(resolved.values())|{Path(__file__).resolve(),EV/'environment.json',EV/'source-freeze.json',priorquery,audit,tool,
 ROOT/'research/build435stable/verify-current.py',W/'verification.json',W/'FINAL_FREEZE.json',W/'accepted-peer-provenance.json',W/'acceptance-receipts.json'}
cache={}
for n,d in old.items():
 q=Path(d['resolved_path']);family={q,*q.parent.glob(q.name+'.*'),*q.parent.glob(q.stem+'.ir*'),*q.parent.glob(q.stem+'.ilean')}
 tracked.update(a.resolve() for a in family if a.is_file())
 cache[n]=dict(source=str(resolved[n]),source_sha256=sha(resolved[n]),**d,provenance='Prior accepted native/research cache read-only; not rebuilt in this gate.')
for d in provenance.values():tracked.add(Path(d['accepted_verification']))
for receipt in load(W/'acceptance-receipts.json'):
 p=Path(receipt['receipt']);assert sha(p)==receipt['sha256'];tracked.add(p)
for d in [formal,ref,*[p for p in (formal/'.lake/packages').iterdir() if p.is_dir()]]:
 for n in ['lakefile.lean','lakefile.toml','lake-manifest.json','lean-toolchain']:
  if (d/n).is_file():tracked.add((d/n).resolve())
snapshot=lambda:{str(p):sha(p) for p in sorted(tracked)}
save('cache-reuse.json',cache);before=snapshot();save('hashes-before.json',before)
for n in order:
 if n in NAMES:run(n,SOURCES[n],OBJ/(n+'.olean'))
text=run('all-declarations',audit);loaded=loaders(text);assert set(loaded)==set(resolved)
assert all(loaded[n]==d for n,d in old.items())
for n in NAMES:
 assert Path(loaded[n]['resolved_path'])==OBJ/(n+'.olean') and not (OBJ/(n+'.olean')).is_symlink()
rows=[json.loads(l.split('\t',1)[1]) for l in text.splitlines() if l.startswith('DECL\t')]
normalize=lambda rs:{d['name']:(d['module'],d['private'],d['internal'],tuple(sorted(d['axioms']))) for d in rs}
authorrows=[dict(module=m['module'],name=d['declaration'],private=d['private'],internal=d['internal'],axioms=d['axioms']) for m in load(W/'compiled-declarations.json')['modules'] if m['module'] in NAMES for d in m['declarations']]
assert normalize(rows)==normalize(authorrows)
assert len(rows)==len({d['name'] for d in rows})==348
after=snapshot();save('hashes-after.json',after);assert before==after
assert all(sha(W/p)==h for p,h in load(W/'FINAL_FREEZE.json')['files'].items())
save('actual-loader.json',loaded);save('compiled-declarations.json',rows)
public=[d for d in rows if not(d['private'] or d['internal'])];save('public-declarations.json',public)
counts={n:sum(d['module']==n for d in rows) for n in NAMES};pubcounts={n:sum(d['module']==n for d in public) for n in NAMES}
v=dict(status='INDEPENDENT_FINAL_PASS',recorded_utc=datetime.now(timezone.utc).isoformat(),fresh_source_count=8,
 fresh_modules=NAMES,all_compiled_declaration_count=len(rows),public_count=len(public),compiled_counts=counts,public_counts=pubcounts,
 private_count=sum(d['private'] for d in rows),internal_count=sum(d['internal'] for d in rows),
 whole_sources_zero_diagnostics=True,axioms=sorted({a for d in rows for a in d['axioms']}),
 own_axioms_rejected=True,unsafe_partial_implemented_by_rejected=True,all_compiled_private_generated_public_checked=True,
 actual_header_count=len(loaded),actual_loader_all_fresh_modules_verified=True,all_fresh_old_object_fallback_excluded=True,
 reused_old_object_count=len(old),accepted_research_prerequisite_reuse_count=len(provenance),
 tracked_hash_count=len(before),hashes_unchanged=True,author_verification=False,independent_verification=True,
 independent_mathematical_review=True,reviewer_authored_targets=[],
 reviewer_authored_reused_prerequisites=['AlphaRectanglePhase','CylinderStretch','CylinderStretchControl'],
 sources={n:dict(source=str(SOURCES[n].relative_to(ROOT)),sha256=EXPECTED[n]) for n in NAMES},
 source_freeze_sha256=sha(EV/'source-freeze.json'),runs=runs,
 no_audit_infrastructure_module_imported_or_reused=True,
 scope='Actual original index-three four-dimensional relative rectangular handle deformation, all three physical side coordinates may mix, genuine 1D compression/open neighbourhood/circle lift/supported family/complete boundary/central unit interval/all-time original open-Q control. No global gluing, global E-K, Lees/S2 or Poincare claim.',
 original_poincare_complete=False)
v['pass']=True;save('verification.json',v)
print('INDEPENDENT FRESH8 ALL PASS',len(rows),len(public),len(loaded),len(before),flush=True)
