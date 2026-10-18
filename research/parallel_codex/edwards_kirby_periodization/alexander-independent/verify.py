"""Independent review of the two Alexander producers; fresh actual sources, all compiled declarations, accepted independent21 prerequisite closure reused readonly."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[2];OBJ=EV/'objects';OBJ.mkdir(exist_ok=False)
MOD='AlexanderIndependent';freeze_path=EV/'SOURCE_FREEZE.json';freeze=json.loads(freeze_path.read_text());FRESH=freeze['fresh_modules'];TARGETS={n:ROOT/d['source'] for n,d in freeze['sources'].items()}; PRIOR=freeze['accepted_research_prerequisites']; TARGETS.update({n:ROOT/d['source'] for n,d in PRIOR.items()})
PEER=W/'original-local-independent'; accepted_loader=json.loads((PEER/'actual-loader.json').read_text())
cfg=json.loads((W/'cylinder-strip-development/environment.json').read_text());TOOL=Path(cfg['tool']);CWD=Path(cfg['cwd'])
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel=lambda p:str(Path(p).relative_to(ROOT))
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
sp=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
search=[Path(p) for p in json.loads((W/'cylinder-stretch-environment.json').read_text())['source_search_paths']]+[ROOT/'stable435/differential-geometry',ROOT/'stable435/formal']
base=[PEER/'objects']+[Path(p) for p in cfg['LEAN_PATH'].split(':')];assert all('/research/' not in str(p) for p in base[1:])
assert json.loads((PEER/'verification.json').read_text())['pass']
for n,d in PRIOR.items():
 assert sha(ROOT/d['source'])==d['sha256'],('changed accepted source',n)
 assert sha(PEER/'objects'/(n+'.olean'))==accepted_loader[n]['sha256'],('changed accepted object',n)
for n,d in freeze['sources'].items():
 assert sha(ROOT/d['source'])==d['sha256']
 assert all(not (p/(n+'.olean')).exists() for p in base),('research object fallback',n)
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b',parser.without_comments((ROOT/d['source']).read_text())),n
E=os.environ.copy();E.pop('LEAN_SYSROOT',None);E.pop('LEAN_SRC_PATH',None);E['LEAN_PATH']=':'.join([str(OBJ),*map(str,base)])
save('environment.json',dict(tool=str(TOOL),cwd=str(CWD),LEAN_PATH=E['LEAN_PATH'],source_search_paths=list(map(str,search)),scope='Empty own objects plus accepted original-local-independent21 objects and readonly native libraries. Only ParametricAlexander and OriginalLocalExtensionAlexander freshly rebuilt; author target objects absent from paths; all compiled declarations audited.'))
def imports(p):
 out=[];pre=False
 for line in parser.without_comments(p.read_text()).splitlines():
  line=line.strip()
  if not line or line=='module':continue
  if line=='prelude':pre=True;continue
  match=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not match:break
  out.extend(match[1].split())
 if not pre and 'Init' not in out:out.insert(0,'Init')
 return out
resolved={};order=[]
def resolve(n):
 if n in resolved:return
 f=Path(*n.split('.')).with_suffix('.lean');s=TARGETS.get(n) or next((p/f for p in search if(p/f).is_file()),None);assert s,('source missing',n);resolved[n]=s.resolve()
 for d in imports(s):resolve(d)
 order.append(n)
for n in FRESH:resolve(n)
assert set(FRESH)=={n for n in order if n in FRESH};save('real-headers.json',{n:rel(p) for n,p in resolved.items()});save('fresh-build-order.json',[n for n in order if n in FRESH])
assert {n for n,p in resolved.items() if '/research/' in str(p)}==set(FRESH)|set(PRIOR), 'unproven research prerequisite' 
runs=[]
def run(stage,p,out=None):
 cmd=[str(TOOL),'-DautoImplicit=false','--root='+str(p.parent),str(p)]+(['-o',str(out)] if out else [])
 t=time.monotonic();r=subprocess.run(cmd,cwd=CWD,env=E,capture_output=True,text=True);log=r.stdout+r.stderr;(EV/(stage+'.log')).write_text(log)
 item=dict(stage=stage,command=cmd,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),seconds=time.monotonic()-t)
 if out:item.update(output=rel(out),object_sha256=sha(out) if r.returncode==0 else None)
 runs.append(item);save('runs.json',runs);print(stage,r.returncode,len(log.encode()),flush=True)
 assert r.returncode==0 and 'error:' not in log,(stage,log)
 if out:assert not log,(stage,log)
 else:assert 'warning:' not in log,(stage,log)
 return log
loader_code='''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
def loaders(log):
 return {v[1]:dict(selected_path=v[2],resolved_path=str(Path(v[2]).resolve()),sha256=sha(v[2])) for line in log.splitlines() if (v:=line.split('\t'))[0]=='LOAD'}
external=sorted({d for n in FRESH for d in imports(TARGETS[n]) if d not in FRESH})
p=EV/'PriorLoader.lean';p.write_text(''.join('import '+n+'\n' for n in external)+loader_code)
old=loaders(run('prior-loader',p));assert set(old)==set(resolved)-set(FRESH),('recursive header/native loader mismatch',set(old)^(set(resolved)-set(FRESH)))
for n,d in old.items():
 if n in PRIOR:
  assert Path(d['selected_path'])==PEER/'objects'/(n+'.olean') and d==accepted_loader[n],('accepted provenance mismatch',n)
 else:
  assert '/research/' not in d['resolved_path'],('unexpected research cache',n)
  if n in accepted_loader:assert d==accepted_loader[n],('changed accepted native loader',n)
assert set(PRIOR)<=set(old)
save('prior-loader.json',old)
controls=[EV/'PREREQUISITE_PROVENANCE.json',PEER/'REPORT.md',PEER/'verification.json',PEER/'FINAL_FREEZE.json',PEER/'REVIEW_SOURCE_FREEZE.json',ROOT/'research/terminal_codex_wave_20261018/periodic_lift/verification-003.json',ROOT/'research/terminal_codex_wave_20261018/periodic_lift/HANDOFF-003.md',freeze_path,Path(__file__).resolve(),EV/'environment.json',TOOL,ROOT/'research/build435stable/verify-current.py',W/'cylinder-strip-development/environment.json',W/'cylinder-stretch-environment.json',p]
for p in TARGETS.values():
 for n in ['environment.json','verification.json','Audit.lean']:
  if(p.parent/n).is_file():controls.append(p.parent/n)
tracked=set(resolved.values())|set(controls)
cache={}
for n,d in old.items():
 p=Path(d['resolved_path']);artifacts=sorted(set([p]+list(p.parent.glob(p.name+'.*'))+list(p.parent.glob(p.stem+'.ir*'))+list(p.parent.glob(p.stem+'.ilean'))))
 tracked.update(a.resolve() for a in artifacts)
 cache[n]=dict(source=rel(resolved[n]),source_sha256=sha(resolved[n]),**d,artifacts=[rel(a) for a in artifacts],provenance=('Accepted original-local-independent full fresh21 build, object and source hashes matched; reused readonly this gate.' if n in PRIOR else 'Previously built native toolchain/package/reference object, reused readonly; not freshly rebuilt this gate.'))
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry']+[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if(d/n).is_file():tracked.add((d/n).resolve())
save('cache-reuse.json',cache)
hashes=lambda:{rel(p):sha(p) for p in sorted(tracked)}
names='#['+', '.join('`'+n for n in FRESH)+']'
p=EV/'AllDeclarations.lean';p.write_text(''.join('import '+n+'\n' for n in FRESH)+loader_code+'''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if '''+names+'''.contains env.header.moduleNames[i.toNat]! then
        if ci.isUnsafe then throwError "Unsafe declaration {n}"
        if ci matches .axiomInfo _ then throwError "Own axiom {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\t{env.header.moduleNames[i.toNat]!}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
''')
tracked.add(p)
before=hashes();save('hashes-before.json',before)
for n in order:
 if n in FRESH:run(n,resolved[n],OBJ/(n+'.olean'))

log=run('all-declarations',p);loaded=loaders(log);assert set(loaded)==set(resolved)
for n,d in loaded.items():
 if n in FRESH:assert Path(d['selected_path'])==OBJ/(n+'.olean') and not Path(d['selected_path']).is_symlink(),('not fresh',n,d)
 else:assert d==old[n],('old cache changed path/hash',n)
decl=[]
for line in log.splitlines():
 if line.startswith('DECL\t'):
  _,m,n,i,pr,a=line.split('\t');decl.append(dict(module=m,name=n,internal=i=='true',private=pr=='true',axioms=[x.strip() for x in a.strip('[]').split(',') if x.strip()]))
assert decl and set(d['module'] for d in decl)==set(FRESH)
public=[d for d in decl if not(d['internal'] or d['private'])];own=decl;axes=sorted({a for d in decl for a in d['axioms']})
after=hashes();save('hashes-after.json',after);assert before==after
save('actual-loader.json',loaded);save('compiled-declarations.json',decl);save('public-declarations.json',public)
v=dict(**{'pass':True},sources=freeze['sources'],fresh_source_count=len(FRESH),fresh_research_prerequisite_count=0,accepted_research_prerequisite_reuse_count=len(PRIOR),fresh_modules=FRESH,all_compiled_declaration_count=len(decl),public_count=len(public),compiled_counts={n:sum(d['module']==n for d in decl) for n in FRESH},public_counts={n:sum(d['module']==n and not(d['internal'] or d['private']) for d in decl) for n in FRESH},axioms=axes,actual_header_count=len(loaded),reused_old_object_count=len(old),tracked_hash_count=len(before),hashes_unchanged=True,actual_loader_all_fresh_modules_verified=True,all_author_target_fallback_excluded=True,independent_mathematical_review=True,reviewer_authored_targets=[],source_warning_counts={n:next(r['warnings'] for r in runs if r['stage']==n) for n in FRESH},allowed_source_warning=None,whole_sources_zero_diagnostics=True,scope='Independent nonauthor full semantic review of ParametricAlexander and OriginalLocalExtensionAlexander. Fresh2 complete sources, all private/generated/public declarations checked; accepted independent21 original-local closure reused readonly with exact source/object/evidence hashes. No author target fallback. Actual joint parameter/real-time/point continuity and inverse including zero, same supported original local extension at time1; not a spatially relative or full E-K theorem.',toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat())
save('verification.json',v);print('FINAL PASS fresh',len(FRESH),'allcompiled',len(decl),'public',len(public),'headers',len(loaded),'hashes',len(before),flush=True)
