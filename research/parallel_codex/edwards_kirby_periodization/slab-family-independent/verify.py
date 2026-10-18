"""Independent nonauthor full proof review and fresh3 allcompiled audit: radial fixed exterior, actual slab identity extension, supported same-slab Alexander family."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[2];OBJ=EV/'objects';OBJ.mkdir(exist_ok=False)
MOD='SlabFamilyIndependent';freeze_path=EV/'SOURCE_FREEZE.json';freeze=json.loads(freeze_path.read_text());FRESH=freeze['fresh_modules'];TARGETS={n:ROOT/d['source'] for n,d in freeze['sources'].items()}
PTERM=ROOT/'research/terminal_codex_wave_20261018/parametric_compactification';cfg=json.loads((PTERM/'resume-005/fresh/environment.json').read_text());TOOL=Path(cfg['tool']);CWD=Path(cfg['cwd'])
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel=lambda p:str(Path(p).relative_to(ROOT))
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
sp=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
search=[Path(p) for p in json.loads((ROOT/'research/parallel_codex/edwards_kirby_periodization/cylinder-stretch-environment.json').read_text())['source_search_paths']]+[ROOT/'stable435/differential-geometry',ROOT/'stable435/formal']
base=[Path(p) for p in cfg['LEAN_PATH'].split(':')[1:]];assert all('/research/' not in str(p) for p in base)
for n,d in freeze['sources'].items():
 assert sha(ROOT/d['source'])==d['sha256']
 assert all(not (p/(n+'.olean')).exists() for p in base),('research object fallback',n)
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b',parser.without_comments((ROOT/d['source']).read_text())),n
E=os.environ.copy();E.pop('LEAN_SYSROOT',None);E.pop('LEAN_SRC_PATH',None);E['LEAN_PATH']=':'.join([str(OBJ),*map(str,base)])
save('environment.json',dict(tool=str(TOOL),cwd=str(CWD),LEAN_PATH=E['LEAN_PATH'],source_search_paths=list(map(str,search)),scope='Empty independent own objects plus readonly native package/reference/toolchain/canonical library paths. Exact3 sources freshly compiled, no author/development/peer target fallback. Canonical ParametricRadialCompactification and ParametricAlexander are old readonly caches, not rebuilt here.'))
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
assert all(n in FRESH or '/research/' not in str(p) for n,p in resolved.items()), 'research prerequisite forbidden'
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
assert all('/research/' not in d['resolved_path'] for d in old.values())
save('prior-loader.json',old)
controls=[EV/'author-slab-extension-verification-snapshot.json',EV/'author-supported-family-freeze-snapshot.json',W/'slab-family-source-freeze.json',PTERM/'verification-005.json',PTERM/'HANDOFF-005.md',PTERM/'resume-005/fresh/environment.json',PTERM/'resume-005/fresh/verification.json',W/'slab-family-development/environment.json',W/'slab-family-development/all-declarations.log',W/'radial-fixed-independent/verification.json',W/'radial-fixed-independent/SOURCE_FREEZE.json',W/'RadialFixedExterior-source-freeze.json',ROOT/'research/parallel_codex/open_smoothing_source/sources/edwards_kirby_1971_powell.pdf',freeze_path,Path(__file__).resolve(),EV/'environment.json',TOOL,ROOT/'research/build435stable/verify-current.py',W/'cylinder-strip-development/environment.json',ROOT/'research/parallel_codex/edwards_kirby_periodization/cylinder-stretch-environment.json',p]
for p in TARGETS.values():
 for n in ['environment.json','verification.json','Audit.lean']:
  if(p.parent/n).is_file():controls.append(p.parent/n)
tracked=set(resolved.values())|set(controls)
cache={}
for n,d in old.items():
 p=Path(d['resolved_path']);artifacts=sorted(set([p]+list(p.parent.glob(p.name+'.*'))+list(p.parent.glob(p.stem+'.ir*'))+list(p.parent.glob(p.stem+'.ilean'))))
 tracked.update(a.resolve() for a in artifacts)
 cache[n]=dict(source=rel(resolved[n]),source_sha256=sha(resolved[n]),**d,artifacts=[rel(a) for a in artifacts],provenance='Previously built native toolchain/package/reference object, reused read-only; not freshly rebuilt in this gate.')
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry']+[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if(d/n).is_file():tracked.add((d/n).resolve())
save('cache-reuse.json',cache)
canonical=['Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ParametricRadialCompactification','Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ParametricAlexander']
assert all(n in old for n in canonical)
save('CANONICAL_REUSE.json',{n:cache[n] for n in canonical})
assert json.loads((W/'radial-fixed-independent/verification.json').read_text())['pass']
assert freeze['sources']['RadialFixedExterior']==json.loads((W/'radial-fixed-independent/SOURCE_FREEZE.json').read_text())['sources']['RadialFixedExterior']

hashes=lambda:{rel(p):sha(p) for p in sorted(tracked)}
names='#['+', '.join('`'+n for n in FRESH)+']'
p=EV/'AllDeclarations.lean';p.write_text(''.join('import '+n+'\n' for n in FRESH)+loader_code+'''open Lean Elab Command in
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
public=[d for d in decl if not(d['internal'] or d['private'])];own=decl;axes=sorted({a for d in decl for a in d['axioms']})
after=hashes();save('hashes-after.json',after);assert before==after
save('actual-loader.json',loaded);save('compiled-declarations.json',decl);save('public-declarations.json',public)
v=dict(**{'pass':True},sources=freeze['sources'],fresh_source_count=len(FRESH),fresh_research_prerequisite_count=0,fresh_modules=FRESH,all_compiled_declaration_count=len(decl),public_count=len(public),compiled_counts={n:sum(d['module']==n for d in decl) for n in FRESH},public_counts={n:sum(d['module']==n and not(d['internal'] or d['private']) for d in decl) for n in FRESH},axioms=axes,actual_header_count=len(loaded),reused_old_object_count=len(old),tracked_hash_count=len(before),hashes_unchanged=True,actual_loader_all_fresh_modules_verified=True,all_author_target_fallback_excluded=True,independent_mathematical_review=True,reviewer_authored_targets=[],source_warning_counts={n:next(r['warnings'] for r in runs if r['stage']==n) for n in FRESH},allowed_source_warning=None,whole_sources_zero_diagnostics=True,scope='Independent nonauthor full proof review and fresh3 complete sources: RadialFixedExterior + HandleSlabIdentityExtension + SupportedSlabFamily; all private/generated/public declarations axiom-checked. No author target fallback. Actual bounded Side times R3 homeomorphism h4 is extended to full E4, compactified by same 2/3-radial-3/2 operator, and Alexander-restricted to same closed slab. Whole attaching sides, support outside norm3, identity parameters, joint forward/inverse continuity, time0 identity and time1 agreement under both source and image norm<=3/2 are proved. Canonical parametric radial/Alexander and other old libraries only readonly source/object/hash snapshot. Actual h4 and original relative4.1 remain unconstructed.',toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat())
save('verification.json',v);print('FINAL PASS fresh',len(FRESH),'allcompiled',len(decl),'public',len(public),'headers',len(loaded),'hashes',len(before),flush=True)
