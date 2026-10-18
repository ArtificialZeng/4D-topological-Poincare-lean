"""Independent nonauthor review: fresh complete SideDoubling/RelativeCylinderTorus and native allcompiled audit; exact accepted prior objects reused readonly."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[2];OBJ=EV/'objects';OBJ.mkdir(exist_ok=False)
MOD='RelativeCylinderTorus';freeze_path=EV/'SOURCE_FREEZE.json';freeze=json.loads(freeze_path.read_text());FRESH=freeze['fresh_modules']
cfg=json.loads((W/'side-doubling-development/environment.json').read_text());TOOL=Path(cfg['tool']);CWD=Path(cfg['cwd'])
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel=lambda p:str(Path(p).relative_to(ROOT))
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
sp=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
search=[W,W.parent/'edwards_kirby_periodization']+[Path(p) for p in cfg['source_search_paths'] if '/research/' not in p]
base=[Path(p) for p in cfg['LEAN_PATH'].split(':')[1:]]
accepted_research=[W/'independent/objects',W.parent/'edwards_kirby_periodization/original-local-independent/objects']
assert [p for p in base if '/research/' in str(p)]==accepted_research
PRIOR=freeze['accepted_research_prerequisites']
accepted_loaders={}
for peer in [W/'independent',W.parent/'edwards_kirby_periodization/original-local-independent']:
 assert json.loads((peer/'verification.json').read_text())['pass']
 accepted_loaders[peer]=json.loads((peer/'actual-loader.json').read_text())
for n,d in PRIOR.items():
 assert sha(ROOT/d['source'])==d['sha256'],('changed accepted source',n)
 peer=ROOT/d['accepted_peer']
 assert sha(peer/'objects'/(n+'.olean'))==d['object_sha256']==accepted_loaders[peer][n]['sha256'],('changed accepted object',n)

for n,d in freeze['sources'].items():
 assert sha(ROOT/d['source'])==d['sha256']
 assert all(not (p/(n+'.olean')).exists() for p in base),('research object fallback',n)
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b',parser.without_comments((ROOT/freeze['sources'][n]['source']).read_text())),n
E=os.environ.copy();E.pop('LEAN_SYSROOT',None);E.pop('LEAN_SRC_PATH',None);E['LEAN_PATH']=':'.join([str(OBJ),*map(str,base)])
save('environment.json',dict(tool=str(TOOL),cwd=str(CWD),LEAN_PATH=E['LEAN_PATH'],source_search_paths=list(map(str,search)),scope='Empty new two-source objects plus exact accepted collar2 peer and original-local peer21 objects and native paths. No new target author/development fallback.'))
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
 f=Path(*n.split('.')).with_suffix('.lean');s=next((p/f for p in search if(p/f).is_file()),None);assert s,('source missing',n);resolved[n]=s.resolve()
 for d in imports(s):resolve(d)
 order.append(n)
resolve(MOD);assert set(FRESH)=={n for n in order if n in FRESH};save('real-headers.json',{n:rel(p) for n,p in resolved.items()});save('fresh-build-order.json',[n for n in order if n in FRESH])
runs=[]
def run(stage,p,out=None):
 cmd=[str(TOOL),'-DautoImplicit=false','--root='+str(p.parent),str(p)]+(['-o',str(out)] if out else [])
 t=time.monotonic();r=subprocess.run(cmd,cwd=CWD,env=E,capture_output=True,text=True);log=r.stdout+r.stderr;(EV/(stage+'.log')).write_text(log)
 item=dict(stage=stage,command=cmd,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),seconds=time.monotonic()-t)
 if out:item.update(output=rel(out),object_sha256=sha(out) if r.returncode==0 else None)
 runs.append(item);save('runs.json',runs);print(stage,r.returncode,len(log.encode()),flush=True)
 assert r.returncode==0 and 'warning:' not in log and 'error:' not in log,(stage,log)
 if out:assert not log,(stage,log)
 return log
loader_code='''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
def loaders(log):
 return {v[1]:dict(selected_path=v[2],resolved_path=str(Path(v[2]).resolve()),sha256=sha(v[2])) for line in log.splitlines() if (v:=line.split('\t'))[0]=='LOAD'}
external=sorted({d for n in FRESH for d in imports(ROOT/freeze['sources'][n]['source']) if d not in FRESH})
p=EV/'PriorLoader.lean';p.write_text(''.join('import '+n+'\n' for n in external)+loader_code)
old=loaders(run('prior-loader',p));assert set(old)==set(resolved)-set(FRESH),('recursive header/native loader mismatch',set(old)^(set(resolved)-set(FRESH)))
assert {n for n,d in old.items() if '/research/' in d['resolved_path']}==set(PRIOR)
for n,d in old.items():
 if n in PRIOR:
  peer=ROOT/PRIOR[n]['accepted_peer']
  assert d==accepted_loaders[peer][n] and Path(d['selected_path'])==peer/'objects'/(n+'.olean'),('accepted loader mismatch',n)
 else:
  assert '/research/' not in d['resolved_path'],('unexpected research object',n)
assert {n for n,p in resolved.items() if '/research/' in str(p)}==set(FRESH)|set(PRIOR)

save('prior-loader.json',old)
controls=[EV/'author-verification-snapshot.json',EV/'PREREQUISITE_PROVENANCE.json',W/'relative-cylinder-evidence/verification.json',W/'relative-cylinder-source-freeze.json',freeze_path,Path(__file__).resolve(),EV/'environment.json',TOOL,ROOT/'research/build435stable/verify-current.py',W/'side-doubling-development/environment.json',p,
ROOT/'research/parallel_codex/edwards_kirby_periodization/next-global-consumer-review/REPORT.md',
ROOT/'research/parallel_codex/open_smoothing_source/sources/edwards_kirby_1971_powell.pdf',
ROOT/'research/parallel_codex/open_smoothing_source/sources/edwards_kirby_1971_powell.txt',
ROOT/'research/parallel_codex/edwards_kirby_periodization/next-global-consumer-review/ek-p66.png',
ROOT/'research/parallel_codex/edwards_kirby_periodization/next-global-consumer-review/ek-p67.png']
controls.extend([W/'source-freeze.json',W/'evidence/verification.json',W/'independent/verification.json',W/'independent/FINAL_REVIEW_FREEZE.json',W.parent/'edwards_kirby_periodization/original-local-independent/verification.json'])
for peer in [W/'independent',W.parent/'edwards_kirby_periodization/original-local-independent']:
 for n in ['REPORT.md','actual-loader.json','SOURCE_FREEZE.json','REVIEW_SOURCE_FREEZE.json','FINAL_REVIEW_FREEZE.json','FINAL_FREEZE.json','verification.json']:
  if (peer/n).is_file():controls.append(peer/n)
tracked=set(resolved.values())|set(controls)
cache={}
for n,d in old.items():
 p=Path(d['resolved_path']);artifacts=sorted(set([p]+list(p.parent.glob(p.name+'.*'))+list(p.parent.glob(p.stem+'.ir*'))+list(p.parent.glob(p.stem+'.ilean'))))
 tracked.update(a.resolve() for a in artifacts)
 cache[n]=dict(source=rel(resolved[n]),source_sha256=sha(resolved[n]),**d,artifacts=[rel(a) for a in artifacts],provenance=('Previously independently reviewed research object, reused read-only; not freshly rebuilt in this gate.' if '/research/' in d['resolved_path'] else 'Previously built native toolchain/package/reference object, reused read-only; not freshly rebuilt in this gate.'))
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry']+[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if(d/n).is_file():tracked.add((d/n).resolve())
save('cache-reuse.json',cache)
hashes=lambda:{rel(p):sha(p) for p in sorted(tracked)}
names='#['+', '.join('`'+n for n in FRESH)+']'
p=EV/'AllDeclarations.lean';p.write_text('import '+MOD+'\n'+loader_code+'''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if '''+names+'''.contains env.header.moduleNames[i.toNat]! then
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial declaration {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by declaration {n}"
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
public=[d for d in decl if not(d['internal'] or d['private'])];own=[d for d in decl if d['module']==MOD];axes=sorted({a for d in decl for a in d['axioms']})
after=hashes();save('hashes-after.json',after);assert before==after
save('actual-loader.json',loaded);save('compiled-declarations.json',decl);save('public-declarations.json',public)
v=dict(**{'pass':True},fresh_source_count=len(FRESH),fresh_modules=FRESH,source_freeze_sha256=sha(freeze_path),all_compiled_declaration_count=len(decl),public_count=len(public),compiled_counts={n:sum(d['module']==n for d in decl) for n in FRESH},public_counts={n:sum(d['module']==n and not(d['internal'] or d['private']) for d in decl) for n in FRESH},axioms=axes,whole_sources_zero_diagnostics=True,actual_header_count=len(loaded),reused_old_object_count=len(old),tracked_hash_count=len(before),hashes_unchanged=True,actual_loader_all_fresh_modules_verified=True,all_fresh_old_object_fallback_excluded=True,author_verification=False,independent_verification=True,independent_mathematical_review=True,reviewer_authored_targets=[],reviewer_authored_reused_prerequisites=['CylinderStretch','CylinderStretchControl'],accepted_research_prerequisite_reuse_count=len(PRIOR),sources=freeze['sources'],own_axioms_rejected=True,unsafe_partial_implemented_by_rejected=True,scope='Independent nonauthor full mathematical review of both new sources. Exact12 accepted research prerequisite objects/source/evidence hashes pinned and reused read-only. Actual spatial side doubling supplies IoD openness and side-torus surjectivity, consumed by the same relative CylinderPasting/Quotient homeomorphism family with complete side fixation, joint forward/inverse continuity, whole-cylinder formula and inclusion normalization. Two new sources fresh; exact accepted collar/core and E-K research caches and native caches reused read-only. Not yet the raw Emb1 alpha-conjugation or bounded Euclidean lift.',toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat())
assert len([r for r in runs if r['stage'] in FRESH])==2
save('verification.json',v);print('FINAL',json.dumps(v),flush=True)
