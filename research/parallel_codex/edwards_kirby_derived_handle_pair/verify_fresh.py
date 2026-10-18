"""Author fresh whole-source gate; no development-object fallback.

Every reused native source/object pair is checked against the root-accepted
canonical750 integration evidence. Six uncached read-only reference modules and
all fourteen task sources are compiled in an initially empty objects directory.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;ROOT=W.parents[2];EV=W/'evidence';EV.mkdir(exist_ok=False)
OBJ=EV/'objects';OBJ.mkdir();assert not list(OBJ.iterdir())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel=lambda p:str(Path(p).relative_to(ROOT))
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
cfgpath=ROOT/'research/parallel_codex/edwards_kirby_multi_handle/index-two-deformation-independent/environment.json'
cfg=json.loads(cfgpath.read_text());TOOL=Path(cfg['tool']);CWD=Path(cfg['cwd'])
base=[Path(p) for p in cfg['LEAN_PATH'].split(':') if '/research/' not in p]
assert base and all('/research/' not in str(p) for p in base)
search=[W,*[Path(p) for p in cfg['source_search_paths'] if '/research/' not in p]]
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
 f=Path(*n.split('.')).with_suffix('.lean');p=next((d/f for d in search if(d/f).is_file()),None)
 assert p,('source missing',n);resolved[n]=p.resolve()
 for d in imports(p):resolve(d)
 order.append(n)
resolve('NonemptyIndexTwoExample')
own=[n for n in order if resolved[n].parent==W]
assert len(own)==14
native_objects={}
for n in order:
 if n in own:continue
 f=Path(*n.split('.')).with_suffix('.olean');p=next((d/f for d in base if(d/f).is_file()),None)
 if p:native_objects[n]=p.resolve()
fresh=[n for n in order if n in own or n not in native_objects]
freshrefs=[n for n in fresh if n not in own]
assert len(freshrefs)==6 and len(fresh)==20
assert all(not (d/Path(*n.split('.')).with_suffix('.olean')).exists() for n in fresh for d in base)
sources={n:dict(source=rel(resolved[n]),sha256=sha(resolved[n]),kind='task-source' if n in own else 'read-only uncached reference source') for n in fresh}
for n in fresh:
 assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b',parser.without_comments(resolved[n].read_text())),n
freeze=dict(recorded_utc=datetime.now(timezone.utc).isoformat(),target='Actual original finite4D index-two derived pair with entire attaching trace',fresh_modules=fresh,task_modules=own,reference_modules=freshrefs,sources=sources,original_poincare_complete=False,all_indices_pair_proved=False,property4_thickened_embedding_proved=False)
(W/'SOURCE_FREEZE.json').write_text(json.dumps(freeze,indent=2)+'\n')
accepted=ROOT/'research/parallel_codex/edwards_kirby_periodization/integration-relative-foundations'
receipt=json.loads((accepted/'root-acceptance.json').read_text())
assert receipt['status']=='ROOT_ACCEPTED' and receipt['verification_sha256']==sha(accepted/'verification.json')
ac=json.loads((accepted/'fresh-native-cache-reuse.json').read_text())
ah=json.loads((accepted/'fresh-hashes-before.json').read_text())
cache={};tracked=set(resolved.values());native_matched=[]
for n,p in native_objects.items():
 assert n in ac and str(resolved[n]) in ah,('unaccepted native prerequisite',n)
 assert sha(p)==ac[n]['sha256'] and sha(resolved[n])==ah[str(resolved[n])],('changed accepted source/object',n)
 artifacts=sorted(set([p]+list(p.parent.glob(p.name+'.*'))+list(p.parent.glob(p.stem+'.ir*'))+list(p.parent.glob(p.stem+'.ilean'))+list(p.parent.glob(p.stem+'.trace'))))
 tracked.update(a.resolve() for a in artifacts)
 cache[n]=dict(source=rel(resolved[n]),source_sha256=sha(resolved[n]),resolved_path=str(p),sha256=sha(p),artifacts=[rel(a) for a in artifacts],accepted_source_and_object_exact=True,provenance='Exact match to root-accepted canonical750 source/cache evidence, reused read-only; not freshly rebuilt.')
 native_matched.append(n)
 # Lean selects one package-prefix directory. Overlay only the actually reused
 # DifferentialGeometry cache families, with symlinks to their frozen native files.
 if n.startswith('DifferentialGeometry.'):
  f=Path(*n.split('.')).with_suffix('.olean');q=OBJ/f;q.parent.mkdir(parents=True,exist_ok=True)
  for a in artifacts:
   if a.name.startswith(p.stem):
    target=q.parent/a.name
    if not target.exists():target.symlink_to(a)
save('cache-reuse.json',cache)
save('prerequisite-provenance.json',dict(root_receipt=rel(accepted/'root-acceptance.json'),root_receipt_sha256=sha(accepted/'root-acceptance.json'),accepted_verification_sha256=sha(accepted/'verification.json'),matched_native_source_object_count=len(native_matched),mismatches=[],research_cache_reuse_count=0,all_old_native_rebuilt=False,fresh_uncached_reference_count=len(freshrefs)))
E=os.environ.copy();E.pop('LEAN_SYSROOT',None);E.pop('LEAN_SRC_PATH',None)
E['LEAN_PATH']=':'.join([str(OBJ),*map(str,base)])
save('environment.json',dict(tool=str(TOOL),cwd=str(CWD),LEAN_PATH=E['LEAN_PATH'],source_search_paths=list(map(str,search)),objects_initially_empty=True,development_objects_excluded=True,scope='Author full fourteen-source plus six actual uncached reference-source rebuild; exact root-accepted native old cache overlay. No other research objects. Not an independent review.'))
save('real-headers.json',{n:rel(p) for n,p in resolved.items()});save('build-order.json',fresh)
runs=[]
def run(stage,p,out=None):
 root=W if p.parent==W else (EV if p.parent==EV else next(d for d in search if p.is_relative_to(d)))
 cmd=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(root),str(p)]+(['-o',str(out)] if out else [])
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
p=EV/'AllDeclarations.lean';p.write_text('import NonemptyIndexTwoExample\n'+loader+'''open Lean Elab Command in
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

#check EdwardsKirbyDerivedHandlePair.exists_indexTwo_derived_pair
#check EdwardsKirbyDerivedHandlePair.actualProductHomeomorph
#check EdwardsKirbyDerivedHandlePair.actual_recombine_mem_lowerTrace_iff
#check EdwardsKirbyDerivedHandlePair.exists_actual_indexTwo_example
''')
controls=[Path(__file__).resolve(),W/'SOURCE_FREEZE.json',W/'COORDINATE_PROVENANCE.json',W/'source.md',W/'problem.md',W/'BarycentricCoordinates.lean',W/'dependency-DerivedNeighborhoodRetraction.log',ROOT/'stable435/differential-geometry/DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodRetraction.lean',cfgpath,TOOL,ROOT/'research/build435stable/verify-current.py',EV/'environment.json',EV/'AllDeclarations.lean',EV/'PriorLoader.lean',accepted/'root-acceptance.json',accepted/'verification.json',accepted/'fresh-native-cache-reuse.json',accepted/'fresh-hashes-before.json',ROOT/'research/parallel_codex/open_smoothing_source/sources/edwards_kirby_1971_powell.pdf',ROOT/'research/parallel_codex/edwards_kirby_periodization/next-global-consumer-review/ek-p71.png',ROOT/'research/parallel_codex/edwards_kirby_periodization/next-global-consumer-review/ek-p72.png']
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
v=dict(**{'pass':True},author_verification=True,independent_verification=False,fresh_source_count=len(fresh),fresh_task_source_count=len(own),fresh_reference_source_count=len(freshrefs),fresh_modules=fresh,all_compiled_declaration_count=len(decl),public_count=len(pub),task_all_compiled_count=sum(d['module'] in own for d in decl),reference_all_compiled_count=sum(d['module'] in freshrefs for d in decl),compiled_counts={n:sum(d['module']==n for d in decl) for n in fresh},axioms=sorted({a for d in decl for a in d['axioms']}),all_compiled_private_generated_public_checked=True,unsafe_partial_implemented_by_rejected=True,own_axioms_rejected=True,whole_twenty_sources_zero_diagnostics=True,actual_header_count=len(loaded),reused_native_count=len(old),reused_native_accepted_source_object_match_count=len(native_matched),research_cache_reuse_count=0,hashes_unchanged=True,tracked_hash_count=len(before),source_freeze_sha256=sha(W/'SOURCE_FREEZE.json'),actual_loader_all_fresh_modules_verified=True,development_target_fallback_excluded=True,toolchain=version,scope='Constructed actual finite-complex lower/upper cone dual-factor product homeomorphism and complete lower-face trace. In dimension4/card3/interior, actual factors are PL2 balls and give a genuine round D2xD2 pair with whole S1xD2 trace. Concrete nonvacuous finite4D R4 example supplied. Six actual uncached reference sources built alongside fourteen task sources. All prior native source/object pairs match root-accepted canonical750 evidence and are reused read-only.',index2_pair_proved=True,all_indices_pair_proved=False,property4_thickened_embedding_proved=False,global_EK_proved=False,global_S2_proved=False,original_poincare_complete=False,source_or_cached_dependency_defects=['Unused reference DerivedNeighborhoodRetraction fails at line677; no failed object is imported. Its coordinate-only body is locally extracted and freshly verified with provenance.'],runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat())
save('verification.json',v);print('AUTHOR FRESH PASS',len(fresh),'sources;',len(decl),'all-owned;',len(loaded),'actual modules;',len(before),'fixed hashes',flush=True)
