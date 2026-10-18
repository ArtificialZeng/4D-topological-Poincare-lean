"""Independent review of root OriginalLocalExtension; fresh21 full compiled check. Seven prior modules were authored by this reviewer and are disclosed, not counted as non-author semantic review."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[2];OBJ=EV/'objects';OBJ.mkdir(exist_ok=False)
MOD='OriginalLocalExtension';freeze_path=W/(MOD+'-source-freeze.json');freeze=json.loads(freeze_path.read_text());FRESH=freeze['fresh_modules']
author_path=W/'original-local-evidence/verification.json'
author=json.loads(author_path.read_text())
assert author['pass'] and author['fresh_source_count']==21
assert author['source_sha256']==freeze['source_sha256']
assert 'Actual supported local extension' in author['scope']
cfg=json.loads((W/'cylinder-strip-development/environment.json').read_text());TOOL=Path(cfg['tool']);CWD=Path(cfg['cwd'])
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel=lambda p:str(Path(p).relative_to(ROOT))
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
sp=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
search=[Path(p) for p in json.loads((W/'cylinder-stretch-environment.json').read_text())['source_search_paths']]+[ROOT/'stable435/differential-geometry',ROOT/'stable435/formal']
search=[W,ROOT/'research/terminal_codex_wave_20261018/periodic_lift',ROOT/'research/terminal_codex_wave_20261018/parametric_compactification']+search
base=[Path(p) for p in cfg['LEAN_PATH'].split(':')];assert all('/research/' not in str(p) for p in base)
for n,d in freeze['sources'].items():
 assert sha(ROOT/d['source'])==d['sha256']
 assert all(not (p/(n+'.olean')).exists() for p in base),('research object fallback',n)
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b',parser.without_comments((ROOT/freeze['sources'][n]['source']).read_text())),n
E=os.environ.copy();E.pop('LEAN_SYSROOT',None);E.pop('LEAN_SRC_PATH',None);E['LEAN_PATH']=':'.join([str(OBJ),*map(str,base)])
save('environment.json',dict(tool=str(TOOL),cwd=str(CWD),LEAN_PATH=E['LEAN_PATH'],source_search_paths=list(map(str,search)),scope='Empty own objects plus native-only search paths; all twenty-one frozen research modules freshly built, with no author/development/peer object fallback for them.'))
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
 allowed_warning=stage=='ParametricRadialCompactification' and log.count('warning:')==1 and '`Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead' in log
 assert r.returncode==0 and ('warning:' not in log or allowed_warning) and 'error:' not in log,(stage,log)
 if out:assert not log or allowed_warning,(stage,log)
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
assert all('/research/' not in d['resolved_path'] for d in old.values())
save('prior-loader.json',old)
controls=[freeze_path,Path(__file__).resolve(),EV/'environment.json',TOOL,ROOT/'research/build435stable/verify-current.py',W/'cylinder-strip-development/environment.json',W/'cylinder-stretch-environment.json',p]
controls.extend([author_path,W/'AlphaPlane-source-freeze.json',W/'alpha-plane-evidence/verification.json',W/'AlphaFour-source-freeze.json',W/'alpha-four-evidence/verification.json',W/'alpha-four-independent/verification.json',W/'AlphaConjugatedFamily-source-freeze.json',W/'alpha-conjugated-independent/verification.json',W/'OriginalTorusFamily-source-freeze.json',W/'original-torus-independent/verification.json'])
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
hashes=lambda:{rel(p):sha(p) for p in sorted(tracked)}
before=hashes();save('hashes-before.json',before)
for n in order:
 if n in FRESH:run(n,resolved[n],OBJ/(n+'.olean'))
names='#['+', '.join('`'+n for n in FRESH)+']'
p=EV/'AllDeclarations.lean';p.write_text('import '+MOD+'\n'+loader_code+'''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if '''+names+'''.contains env.header.moduleNames[i.toNat]! then
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\t{env.header.moduleNames[i.toNat]!}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
''')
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
v=dict(**{'pass':True},source=rel(W/(MOD+'.lean')),source_sha256=sha(W/(MOD+'.lean')),fresh_source_count=len(FRESH),review_target_source_count=1,fresh_prerequisite_count=len(FRESH)-1,fresh_modules=FRESH,all_compiled_declaration_count=len(decl),public_count=len(public),target_all_compiled_count=len(own),target_public_count=sum(not(d['internal'] or d['private']) for d in own),compiled_counts={n:sum(d['module']==n for d in decl) for n in FRESH},public_counts={n:sum(d['module']==n and not(d['internal'] or d['private']) for d in decl) for n in FRESH},axioms=axes,whole_sources_zero_diagnostics=False,target_source_zero_diagnostics=True,allowed_deprecation_warning_count=1,actual_header_count=len(loaded),reused_old_object_count=len(old),tracked_hash_count=len(before),hashes_unchanged=True,actual_loader_all_fresh_modules_verified=True,all_fresh_old_object_fallback_excluded=True,author_verification=False,independent_mechanical_verification=True,independent_target_mathematical_review=True,whole_closure_non_author_review=False,reviewer_authored_prerequisites=['CylinderImageStrip','CylinderOrbitFibers','CylinderInteriorOpen','CylinderTorusHomeomorph','AlphaRectangles','AlphaFour','AlphaConjugatedFamily'],scope='Independent non-author semantic review of root OriginalLocalExtension with full reading of its actual lift/radial interfaces and proofs; independent fresh compilation of all21 frozen research sources with complete private/generated axiom enumeration. Seven earlier prerequisites were authored by this reviewer and are disclosed, not claimed as all21 non-author mathematical review. Existing native dependencies reused read-only; all21 author/development research object fallbacks excluded. Actual original Emb4 open neighborhood produces one whole-space supported homeomorphism family, both joint continuities, original-inclusion identity, exact closed-unit-cube extension and both directions fixed outside the strict three-cube. One known ParametricRadialCompactification deprecation warning is explicitly preserved; other complete sources zero diagnostics. Not the full E-K deformation/relative-isotopy theorem',toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat())
source_runs=[r for r in runs if r['stage'] in FRESH]
assert len(source_runs)==21 and sum(r['warnings'] for r in source_runs)==1
assert all(r['diagnostic_bytes']==0 for r in source_runs if r['stage']!='ParametricRadialCompactification')
v['observed_source_warning_count']=sum(r['warnings'] for r in source_runs)
v['all_other_sources_zero_diagnostics']=True
v['known_warning_module']='ParametricRadialCompactification'
save('verification.json',v);print('FINAL',json.dumps(v),flush=True)
