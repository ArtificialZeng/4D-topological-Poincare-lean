"""Author whole-closure fresh build: no old research-object or own-target fallback.

All 23 new sources, the accepted prior20 and the actual rectangular model are
rebuilt. Native caches are checked against root-accepted integration evidence.
This is author verification, not an independent review or default Lake build.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;ROOT=W.parents[2]
PRIOR=W.parent/'edwards_kirby_derived_handle_pair'
GEO=W.parent/'edwards_kirby_uniform_handle_step'
PEER=ROOT/'research/terminal_codex_wave_20261018/parametric_compactification/resume-011'
NATIVE=W.parent/'edwards_kirby_periodization/integration-relative-foundations'
EV=W/'evidence';EV.mkdir(exist_ok=False);OBJ=EV/'objects';OBJ.mkdir()
assert not list(OBJ.iterdir())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel=lambda p:str(Path(p).relative_to(ROOT))
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
cfgpath=PRIOR/'evidence/environment.json';cfg=json.loads(cfgpath.read_text())
TOOL=Path(cfg['tool']);CWD=Path(cfg['cwd'])
base=[Path(p) for p in cfg['LEAN_PATH'].split(':') if '/research/' not in p]
assert base and all('/research/' not in str(p) for p in base)
search=[W,PRIOR,GEO,*[Path(p) for p in cfg['source_search_paths'] if '/research/' not in p]]
sp=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
def imports(p):
 out=[];pre=False
 for line in parser.without_comments(p.read_text()).splitlines():
  line=line.strip()
  if not line or line=='module':continue
  if line=='prelude':pre=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  out.extend(m[1].split())
 if not pre and 'Init' not in out:out.insert(0,'Init')
 return out
resolved={};order=[]
def resolve(n):
 if n in resolved:return
 f=Path(*n.split('.')).with_suffix('.lean')
 p=next((d/f for d in search if(d/f).is_file()),None)
 assert p,('source missing',n);resolved[n]=p.resolve()
 for d in imports(p):resolve(d)
 order.append(n)
for p in sorted(W.glob('*.lean')):resolve(p.stem)
own=[n for n in order if resolved[n].parent==W]
prior=[n for n in order if resolved[n].parent==PRIOR]
geometry=[n for n in order if resolved[n].parent==GEO]
assert len(own)==23 and len(prior)==14 and geometry==['RectangularHandleGeometry']
native_objects={}
for n in order:
 if n in own+prior+geometry:continue
 f=Path(*n.split('.')).with_suffix('.olean')
 p=next((d/f for d in base if(d/f).is_file()),None)
 if p:native_objects[n]=p.resolve()
fresh=[n for n in order if n not in native_objects]
refs=[n for n in fresh if n not in own+prior+geometry]
assert len(refs)==6 and len(fresh)==44
assert all(not (d/Path(*n.split('.')).with_suffix('.olean')).exists() for n in fresh for d in base)
for n in fresh:
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',parser.without_comments(resolved[n].read_text())),n
peer_receipt=json.loads((PEER/'root-acceptance.json').read_text())
assert peer_receipt['status']=='ROOT_ACCEPTED_ACTUAL_CLOSED_INDEX_TWO_DERIVED_PAIR'
assert peer_receipt['verification_sha256']==sha(PEER/'verification.json')
peer_sources=json.loads((PEER/'SOURCE_FREEZE.json').read_text())['sources']
assert set(peer_sources)==set(prior+refs)
for n,d in peer_sources.items():assert Path(d['source'])==resolved[n] and d['sha256']==sha(resolved[n]),n
oldfreeze=json.loads((PRIOR/'FINAL_FREEZE.json').read_text())
oldartifacts={}
for n,h in oldfreeze['files'].items():
 p=PRIOR/n;assert sha(p)==h,('prior frozen artifact changed',n);oldartifacts[rel(p)]=h
assert sha(resolved['RectangularHandleGeometry'])=='bb3a08867419d8dd54a044d0874e3e82e6da38eabbcb9d1a9d25ae6583d5b439'
sources={n:dict(source=rel(resolved[n]),sha256=sha(resolved[n]),kind=(
 'new task source' if n in own else 'root-accepted prior task source, rebuilt' if n in prior else
 'actual frozen uniform rectangular model source, rebuilt' if n in geometry else 'read-only uncached reference source, rebuilt')) for n in fresh}
freeze=dict(recorded_utc=datetime.now(timezone.utc).isoformat(),sources=sources,
 fresh_modules=fresh,task_modules=own,accepted_prior_modules=prior,uniform_model_modules=geometry,
 reference_modules=refs,scope='Actual all-index closed pairs, open-star product and protected expanded physical chart; no global finite selection/composition or Poincare completion.',
 proof_bodies_stopped=True,old_sources_unchanged=True)
(W/'SOURCE_FREEZE.json').write_text(json.dumps(freeze,indent=2)+'\n')
receipt=json.loads((NATIVE/'root-acceptance.json').read_text())
assert receipt['status']=='ROOT_ACCEPTED' and receipt['verification_sha256']==sha(NATIVE/'verification.json')
ac=json.loads((NATIVE/'fresh-native-cache-reuse.json').read_text())
ah=json.loads((NATIVE/'fresh-hashes-before.json').read_text())
tracked=set(resolved.values())|{ROOT/p for p in oldartifacts};cache={}
for n,p in native_objects.items():
 assert n in ac and str(resolved[n]) in ah,('unaccepted native prerequisite',n)
 assert sha(p)==ac[n]['sha256'] and sha(resolved[n])==ah[str(resolved[n])],('changed accepted native source/object',n)
 artifacts=sorted(set([p]+list(p.parent.glob(p.name+'.*'))+list(p.parent.glob(p.stem+'.ir*'))+list(p.parent.glob(p.stem+'.ilean'))+list(p.parent.glob(p.stem+'.trace'))))
 tracked.update(a.resolve() for a in artifacts)
 cache[n]=dict(source=rel(resolved[n]),source_sha256=sha(resolved[n]),resolved_path=str(p),sha256=sha(p),
   artifacts=[rel(a) for a in artifacts],accepted_source_and_object_exact=True,
   provenance='Exact root-accepted canonical750 source/cache pair, reused read-only, not rebuilt.')
 if n.startswith('DifferentialGeometry.'):
  q=OBJ/Path(*n.split('.')).with_suffix('.olean');q.parent.mkdir(parents=True,exist_ok=True)
  for a in artifacts:
   if a.name.startswith(p.stem):
    target=q.parent/a.name
    if not target.exists():target.symlink_to(a)
save('cache-reuse.json',cache)
save('prior-frozen-artifacts.json',oldartifacts)
save('prerequisite-provenance.json',dict(
 accepted_prior_root_receipt=rel(PEER/'root-acceptance.json'),accepted_prior_root_receipt_sha256=sha(PEER/'root-acceptance.json'),
 accepted_prior_verification_sha256=sha(PEER/'verification.json'),accepted_prior_twenty_source_hashes_matched=True,
 accepted_prior_research_objects_reused=False,prior_frozen_artifact_count=len(oldartifacts),
 uniform_model_source=rel(resolved['RectangularHandleGeometry']),uniform_model_source_sha256=sha(resolved['RectangularHandleGeometry']),
 uniform_model_source_status='Actual author-frozen model; rebuilt here. This does not independently review the other fourteen uniform-consumer sources.',
 native_root_receipt=rel(NATIVE/'root-acceptance.json'),native_root_receipt_sha256=sha(NATIVE/'root-acceptance.json'),
 matched_native_source_object_count=len(native_objects),mismatches=[],research_cache_reuse_count=0,all_old_native_rebuilt=False))
E=os.environ.copy();E.pop('LEAN_SYSROOT',None);E.pop('LEAN_SRC_PATH',None)
E['LEAN_PATH']=':'.join([str(OBJ),*map(str,base)])
save('environment.json',dict(tool=str(TOOL),cwd=str(CWD),LEAN_PATH=E['LEAN_PATH'],source_search_paths=list(map(str,search)),
 objects_initially_empty=True,development_objects_excluded=True,all_research_object_fallback_excluded=True,
 scope='AUTHOR fresh44: new23 + accepted prior20 + actual frozen rectangular model1. All old native cache pairs match root acceptance and are reused read-only.'))
save('real-headers.json',{n:rel(p) for n,p in resolved.items()});save('build-order.json',fresh)
runs=[]
def run(stage,p,out=None):
 source_root=next(d for d in search if p.is_relative_to(d)) if p.parent!=EV else EV
 cmd=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(source_root),str(p)]+(['-o',str(out)] if out else [])
 t=time.monotonic();r=subprocess.run(cmd,cwd=CWD,env=E,capture_output=True,text=True);log=r.stdout+r.stderr
 (EV/(stage+'.log')).write_text(log)
 item=dict(stage=stage,command=cmd,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),warning_count=log.count('warning:'),seconds=time.monotonic()-t)
 if out:item.update(output=rel(out),object_sha256=sha(out) if r.returncode==0 else None)
 runs.append(item);save('runs.json',runs);print(stage,r.returncode,len(log.encode()),flush=True)
 assert r.returncode==0 and 'warning:' not in log and 'error:' not in log,(stage,log)
 if out:assert not log,(stage,log)
 return log
loader='''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
def loadrecords(log):
 return {v[1]:dict(selected_path=v[2],resolved_path=str(Path(v[2]).resolve()),sha256=sha(v[2])) for line in log.splitlines() if(v:=line.split('\t'))[0]=='LOAD'}
external=sorted({d for n in fresh for d in imports(resolved[n]) if d not in fresh})
p=EV/'PriorLoader.lean';p.write_text(''.join('import '+n+'\n' for n in external)+loader)
old=loadrecords(run('prior-loader',p));assert set(old)==set(native_objects)
for n,d in old.items():assert Path(d['resolved_path'])==native_objects[n] and d['sha256']==cache[n]['sha256']
save('prior-loader.json',old)
names='#['+', '.join('`'+n for n in fresh)+']'
p=EV/'AllDeclarations.lean';p.write_text(''.join('import '+n+'\n' for n in own)+loader+'''open Lean Elab Command in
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

#check EdwardsKirbyExpandedDerivedChart.exists_all_index_derived_pair
#check EdwardsKirbyExpandedDerivedChart.openProductHomeomorph
#check EdwardsKirbyExpandedDerivedChart.bijective_extendedFactor
#check EdwardsKirbyExpandedDerivedChart.exists_all_index_open_chart
#check EdwardsKirbyExpandedDerivedChart.expanded_carrier_fixed_faces_iff_trace
#check EdwardsKirbyExpandedDerivedChart.old_subcomplex_and_preceding_no_coface
#check EdwardsKirbyExpandedDerivedChart.exists_physical_protected_chart
#check EdwardsKirbyExpandedDerivedChart.exists_nonempty_actual_open_chart
''')
controls=[Path(__file__).resolve(),W/'SOURCE_FREEZE.json',W/'source.md',W/'TARGET_AND_PRODUCERS.md',W/'claim.json',cfgpath,TOOL,
 ROOT/'research/build435stable/verify-current.py',EV/'environment.json',EV/'AllDeclarations.lean',EV/'PriorLoader.lean',
 PEER/'root-acceptance.json',PEER/'verification.json',PEER/'SOURCE_FREEZE.json',PEER/'FINAL_FREEZE.json',
 PRIOR/'FINAL_FREEZE.json',NATIVE/'root-acceptance.json',NATIVE/'verification.json',NATIVE/'fresh-native-cache-reuse.json',NATIVE/'fresh-hashes-before.json',
 GEO/'SOURCE_FREEZE.json',GEO/'HANDOFF.md',GEO/'evidence/verification.json',
 ROOT/'stable435/differential-geometry/DifferentialGeometry/Topology/Homeomorph/RadialCompactification.lean',
 ROOT/'research/parallel_codex/open_smoothing_source/sources/edwards_kirby_1971_powell.pdf',
 ROOT/'research/parallel_codex/edwards_kirby_periodization/next-global-consumer-review/ek-p71.png',
 ROOT/'research/parallel_codex/edwards_kirby_periodization/next-global-consumer-review/ek-p72.png']
tracked.update(controls)
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry']+[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if(d/n).is_file():tracked.add((d/n).resolve())
hashes=lambda:{rel(p):sha(p) for p in sorted(tracked)}
before=hashes();save('hashes-before.json',before)
for n in fresh:
 out=OBJ/Path(*n.split('.')).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
 assert not out.exists() and not out.is_symlink(),('not empty fresh target',n)
 run('compile-'+n,resolved[n],out)
log=run('all-declarations',p);loaded=loadrecords(log);assert set(loaded)==set(resolved)
for n,d in loaded.items():
 if n in fresh:
  target=OBJ/Path(*n.split('.')).with_suffix('.olean')
  assert Path(d['selected_path'])==target and not target.is_symlink(),('fresh target fallback',n,d)
 else:assert d==old[n],('changed old native loader',n)
decl=[]
for line in log.splitlines():
 if line.startswith('DECL\t'):
  _,m,n,i,pr,a=line.split('\t');decl.append(dict(module=m,name=n,internal=i=='true',private=pr=='true',axioms=[x.strip() for x in a.strip('[]').split(',') if x.strip()]))
assert set(d['module'] for d in decl)==set(fresh)
after=hashes();save('hashes-after.json',after);assert before==after
save('actual-loader.json',loaded);save('compiled-declarations.json',decl)
pub=[d for d in decl if not(d['internal'] or d['private'])];save('public-declarations.json',pub)
version=subprocess.check_output([str(TOOL),'--version'],text=True).strip()
assert version=='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
v=dict(**{'pass':True},author_verification=True,independent_verification=False,
 fresh_source_count=len(fresh),fresh_new_task_source_count=len(own),fresh_prior_accepted_task_source_count=len(prior),
 fresh_reference_source_count=len(refs),fresh_uniform_model_source_count=len(geometry),fresh_modules=fresh,
 all_compiled_declaration_count=len(decl),public_count=len(pub),internal_count=sum(d['internal'] for d in decl),private_count=sum(d['private'] for d in decl),
 new_task_all_compiled_count=sum(d['module'] in own for d in decl),prior_task_all_compiled_count=sum(d['module'] in prior for d in decl),
 reference_all_compiled_count=sum(d['module'] in refs for d in decl),uniform_model_all_compiled_count=sum(d['module'] in geometry for d in decl),
 compiled_counts={n:sum(d['module']==n for d in decl) for n in fresh},axioms=sorted({a for d in decl for a in d['axioms']}),
 all_compiled_private_generated_public_checked=True,unsafe_partial_implemented_by_rejected=True,own_axioms_rejected=True,
 whole_fresh_sources_zero_diagnostics=True,actual_header_count=len(loaded),reused_native_count=len(old),reused_native_accepted_source_object_match_count=len(native_objects),
 research_cache_reuse_count=0,hashes_unchanged=True,tracked_hash_count=len(before),prior_frozen_artifact_count=len(oldartifacts),source_freeze_sha256=sha(W/'SOURCE_FREEZE.json'),
 actual_loader_all_fresh_modules_verified=True,development_target_fallback_excluded=True,all_research_object_fallback_excluded=True,toolchain=version,
 scope='Actual all-index original finite4D round closed pairs; positive-center actual open-star product; actual unbounded radial cone maps; ambient open chart in finrank4; original U/V compact tubes; strict free-half same-cell placement; literal first-k physical chart, whole attaching collar, and actual protected source/annulus separation for arbitrary old no-coface faces, including higher-dimensional initial-L faces. No desired chart/deformation certificate input.',
 all_indices_pair_proved=True,actual_open_star_product_proved=True,actual_local_expanded_physical_chart_proved=True,
 finite_patch_selection_proved_here=False,finite_deformation_composition_proved_here=False,global_EK_proved=False,global_S2_proved=False,original_poincare_complete=False,
 default_Lake_build_performed=False,all_old_native_rebuilt=False,canonical_integration_performed=False,
 source_or_cached_dependency_defects=['Prior coordinate extraction retains known unused reference DerivedNeighborhoodRetraction line677 failure; the failing full module/object is not imported.'],
 runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat())
save('verification.json',v)
print('AUTHOR FRESH PASS',len(fresh),'sources;',len(decl),'all-owned;',len(loaded),'actual modules;',len(before),'fixed hashes',flush=True)
