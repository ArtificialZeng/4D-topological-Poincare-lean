"""Independent nonauthor fresh5; adapted author build plumbing, with independent accepted-input, full safety/ownership and complete provenance checks."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[2];OBJ=EV/'objects';OBJ.mkdir(exist_ok=False)
MOD='IndexTwoDeformation';freeze_path=EV/'SOURCE_FREEZE.json';freeze=json.loads(freeze_path.read_text());FRESH=freeze['fresh_modules']
cfg=json.loads((W/'index-two-deformation-environment.json').read_text());TOOL=Path(cfg['tool']);CWD=Path(cfg['cwd'])
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel=lambda p:str(Path(p).relative_to(ROOT))
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
sp=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
search=list(dict.fromkeys([W,*map(Path,cfg['source_search_paths'])]))
base=[Path(p) for p in cfg['LEAN_PATH'].split(':')[1:]]
A=W.parent/'edwards_kirby_relative_handle'
accepted_research=[W.parent/'edwards_kirby_periodization/multi-coordinate-independent/objects',W.parent/'edwards_kirby_periodization/radial-fixed-independent/objects',W/'root-independent/objects',A/'relative-cylinder-independent/objects',A/'independent/objects',W.parent/'edwards_kirby_periodization/original-local-independent/objects']
assert [p for p in base if '/research/' in str(p)]==accepted_research
from preflight import verify_inputs, verify_dependencies
extra_controls=verify_inputs(base)
for n,d in freeze['sources'].items():
 assert sha(ROOT/d['source'])==d['sha256']
 assert all(not (p/(n+'.olean')).exists() for p in base),('research object fallback',n)
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b',parser.without_comments((ROOT/freeze['sources'][n]['source']).read_text())),n
E=os.environ.copy();E.pop('LEAN_SYSROOT',None);E.pop('LEAN_SRC_PATH',None);E['LEAN_PATH']=':'.join([str(OBJ),*map(str,base)])
save('environment.json',dict(tool=str(TOOL),cwd=str(CWD),LEAN_PATH=E['LEAN_PATH'],source_search_paths=list(map(str,search)),scope='Empty fresh five-source objects plus exact root-accepted multi-coordinate/radial/multi2 and earlier peer prefixes; native old caches reused read-only. No five target author/development fallback.'))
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
 cmd=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(p.parent),str(p)]+(['-o',str(out)] if out else [])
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
assert all('/research/' not in d['resolved_path'] or any(Path(d['resolved_path']).parent==p for p in accepted_research) for d in old.values())
verify_dependencies(old,resolved)
save('prior-loader.json',old)
controls=[freeze_path,Path(__file__).resolve(),EV/'environment.json',TOOL,ROOT/'research/build435stable/verify-current.py',W/'index-two-deformation-environment.json',p,
ROOT/'research/parallel_codex/edwards_kirby_periodization/next-global-consumer-review/REPORT.md',
ROOT/'research/parallel_codex/open_smoothing_source/sources/edwards_kirby_1971_powell.pdf',
ROOT/'research/parallel_codex/open_smoothing_source/sources/edwards_kirby_1971_powell.txt',
ROOT/'research/parallel_codex/edwards_kirby_periodization/next-global-consumer-review/ek-p66.png',
ROOT/'research/parallel_codex/edwards_kirby_periodization/next-global-consumer-review/ek-p67.png']
controls.extend([W/'INDEX_TWO_SOURCE_FREEZE.json',W/'index-two-evidence/verification.json',W/'INDEX_TWO_FINAL_FREEZE.json',W.parent/'edwards_kirby_periodization/multi-coordinate-independent/verification.json',W.parent/'edwards_kirby_periodization/multi-coordinate-root-acceptance.json',W.parent/'edwards_kirby_periodization/radial-fixed-independent/verification.json',W/'SOURCE_FREEZE.json',W/'evidence/verification.json',W/'root-independent/verification.json',W/'root-acceptance.json',A/'source-freeze.json',A/'evidence/verification.json',A/'independent/verification.json',A/'independent/FINAL_REVIEW_FREEZE.json',A/'relative-cylinder-source-freeze.json',A/'relative-cylinder-independent/verification.json',A/'relative-cylinder-independent/FINAL_REVIEW_FREEZE.json',W.parent/'edwards_kirby_periodization/original-local-independent/verification.json'])
controls.extend(extra_controls)
controls.extend([EV/'preflight.py',EV/'PREREQUISITE_PROVENANCE.json'])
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
        if ci.isAxiom then throwError "Own axiom {n}"
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\t{env.header.moduleNames[i.toNat]!}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
''')
p.write_text(p.read_text()+'''
#check EdwardsKirbyMultiHandle.exists_original_indexTwo_deformation
#check EdwardsKirbyMultiHandle.originalIndexTwoDeformation_one_central
#check EdwardsKirbyMultiHandle.originalIndexTwoDeformation_sourceBoundary2
#check MultiCoordinateBlock.parametric_alexander_spec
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
v=dict(**{'pass':True},fresh_source_count=len(FRESH),fresh_modules=FRESH,source_freeze_sha256=sha(freeze_path),all_compiled_declaration_count=len(decl),public_count=len(public),compiled_counts={n:sum(d['module']==n for d in decl) for n in FRESH},public_counts={n:sum(d['module']==n and not(d['internal'] or d['private']) for d in decl) for n in FRESH},axioms=axes,whole_sources_zero_diagnostics=True,actual_header_count=len(loaded),reused_old_object_count=len(old),tracked_hash_count=len(before),hashes_unchanged=True,actual_loader_all_fresh_modules_verified=True,all_fresh_old_object_fallback_excluded=True,author_verification=False,independent_verification=True,independent_mathematical_review=True,reviewer_authored_targets=[],sources=freeze['sources'],accepted_research_prerequisite_reuse_count=23,all_compiled_private_generated_public_checked=True,unsafe_partial_implemented_by_rejected=True,own_axioms_rejected=True,semantic_defects=[],central_spatial_radius=1,outer_source_radius=4,index3_original_deformation_proved=False,global_EK_proved=False,global_S2_proved=False,original_poincare_complete=False,scope='Actual original mixed-coordinate Emb2 open neighborhood -> alpha-plane -> real two-side relative torus -> bounded lift -> actual terminal finite-coordinate Block presentation -> full parametric_alexander_spec -> inverse composition with same original e. Complete original source boundary retained, whole central radius1 fixed at t1, t0 original e, inclusion all-time fixed, arbitrary actual Emb2 open-Q neighborhood control. No extra input cylinder/homeomorphism/lift/extension/deformation certificates. Five whole new sources fresh; all prior caches precise peer/native read-only. Does not claim index3, full finite handle fragmentation, global E-K or Lees realization.',toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat())
assert len([r for r in runs if r['stage'] in FRESH])==5
assert len(decl)==287 and len(public)==96
assert subprocess.check_output([str(TOOL),'--version'],text=True).strip()=='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
save('verification.json',v);print('INDEPENDENT INDEX2 PASS',len(decl),'owned constants;',len(loaded),'actual modules;',len(before),'fixed hashes',flush=True)
