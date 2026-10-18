"""Independent nonauthor gate: exact five native regular-slab sources, no target cache fallback.
All writes stay in this resume-006 directory. Existing prerequisite objects are locked read-only.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json, os, re, subprocess, sys, time
sys.dont_write_bytecode = True
R = Path(__file__).resolve().parent
W = R.parent
A = W.parent/'proper_joint_handles'
ROOT = W.parents[2]
EV = R/'evidence'; EV.mkdir(exist_ok=False)
OBJ = R/'objects'; OBJ.mkdir(exist_ok=False)
CFG_PATH = A/'resume-003/environment.json'
CFG = json.loads(CFG_PATH.read_text())
TOOL = Path(CFG['tool']); CWD = Path(CFG['cwd'])
REFROOT = ROOT/'stable435/differential-geometry'
FREEZE = json.loads((R/'SOURCE_FREEZE.json').read_text())
TARGETS = {n:Path(d['source']) for n,d in FREEZE['sources'].items()}
REFS = {n:REFROOT/(n.replace('.','/')+'.lean') for n in [
    'DifferentialGeometry.Topology.Manifold.InteriorCoordinates',
    'DifferentialGeometry.Topology.Morse.RegularLevel.DirectionalField']}
FRESH = dict(REFS); FRESH.update(TARGETS)
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(name,value): (EV/name).write_text(json.dumps(value,indent=2,ensure_ascii=False)+'\n')
def progress(milestone,**extra):
    value=dict(status='in_progress',milestone=milestone,task='independent_native_capped_regular_slab_field_review',model='gpt-6.1-sol',reasoning_effort='max',reviewer_authored_targets=[],write_scope='resume-006 only',original_poincare_formalization_complete=False,updated_utc=datetime.now(timezone.utc).isoformat(),**extra)
    (R/'progress.json').write_text(json.dumps(value,indent=2)+'\n')
PARSER_PATH = ROOT/'research/build435stable/verify-current.py'
spec = importlib.util.spec_from_file_location('header_parser',PARSER_PATH)
parser = importlib.util.module_from_spec(spec); spec.loader.exec_module(parser)
base = [Path(p) for p in CFG['LEAN_PATH'].split(':') if not Path(p).is_relative_to(A/'resume-003')]
assert len(base)==len(CFG['LEAN_PATH'].split(':'))-1
assert all(not p.is_relative_to(A/'resume-003') for p in base)
for n,p in FRESH.items():
    frag=Path(*n.split('.')).with_suffix('.olean')
    assert not any((d/frag).exists() for d in base),('fresh source has fallback object',n)
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',parser.without_comments(p.read_text())),('forbidden fresh source token',n)
    if n in TARGETS: assert sha(p)==FREEZE['sources'][n]['sha256'],('frozen target changed',n)
expected_refs={
 'DifferentialGeometry.Topology.Manifold.InteriorCoordinates':'00dff6bd786aff2420cfdd61c638aba97e870a6e74dc26ce30e916083a473ca2',
 'DifferentialGeometry.Topology.Morse.RegularLevel.DirectionalField':'53c5ede32d9ccc4cb0612c20bba586457bc9892ee14802cbb44b20263d1afa99'}
for n,p in REFS.items(): assert sha(p)==expected_refs[n]
search=[A]+list(map(Path,CFG['source_search_paths']))
def imports(p):
    result=[]; prelude=False
    for raw in parser.without_comments(p.read_text()).splitlines():
        line=raw.strip()
        if not line or line=='module': continue
        if line=='prelude': prelude=True; continue
        m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
        if not m: break
        result+=m[1].split()
    if not prelude and 'Init' not in result: result.insert(0,'Init')
    return result
resolved={}; order=[]
def visit(n):
    if n in resolved: return
    frag=Path(*n.split('.')).with_suffix('.lean')
    p=FRESH.get(n) or next((d/frag for d in search if (d/frag).is_file()),None)
    assert p,('missing source',n)
    resolved[n]=p.resolve()
    for x in imports(p): visit(x)
    order.append(n)
for n in TARGETS: visit(n)
assert set(FRESH)<=set(resolved)
oldprov_path=A/'resume-003/evidence/import-provenance.json'
oldprov=json.loads(oldprov_path.read_text())
tracked=set(resolved.values())|{TOOL,PARSER_PATH,CFG_PATH,Path(__file__).resolve(),R/'SOURCE_FREEZE.json'}
controls=[]
for rel in ['resume-003/HANDOFF.md','resume-003/verification.json','resume-003/source-sha256.json','resume-003/source-sha256.txt','resume-003/verify003.py','resume-003/environment.json','resume-003/evidence/import-provenance.json','verification.json','source-sha256.json','source-sha256.txt','HANDOFF.md','environment.json','verify.py','build.py','source-order.json','evidence/import-provenance.json']:
    p=A/rel
    if p.is_file(): controls.append(p)
tracked.update(controls)
provenance={}
for n,p in sorted(resolved.items()):
    if n in FRESH: continue
    assert n in oldprov,('module not covered by frozen prerequisite provenance',n)
    old=oldprov[n]; frag=Path(*n.split('.')).with_suffix('.olean')
    logical=next((d/frag for d in base if (d/frag).is_file()),None)
    assert logical,('missing old object',n)
    physical=logical.resolve()
    assert old['source']==str(p) and old['source_sha256']==sha(p),('old source differs',n)
    assert Path(old['physical_object']).resolve()==physical and old['object_sha256']==sha(physical),('old object differs',n)
    artifacts=sorted(set([physical]+list(physical.parent.glob(physical.name+'.*'))+list(physical.parent.glob(physical.stem+'.ir*'))+list(physical.parent.glob(physical.stem+'.ilean'))))
    tracked.update(a.resolve() for a in artifacts)
    provenance[n]=dict(source=str(p),source_sha256=sha(p),logical_object=str(logical),physical_object=str(physical),object_sha256=sha(physical),artifacts=[str(a) for a in artifacts],provenance='Exact existing prerequisite source and object matched to frozen author import provenance; not re-proved by this gate.')
    if n.startswith('DifferentialGeometry.'):
        dest=OBJ/frag; dest.parent.mkdir(parents=True,exist_ok=True)
        for a in artifacts:
            link=dest.parent/a.name
            assert not link.exists() and not link.is_symlink(),('overlay conflict',link)
            link.symlink_to(a)
for d in [ROOT/'stable435/formal',REFROOT]+[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
    for fn in ['lean-toolchain','lake-manifest.json','lakefile.toml','lakefile.lean']:
        if (d/fn).is_file(): tracked.add((d/fn).resolve())
E=os.environ.copy(); E.pop('LEAN_SYSROOT',None); E.pop('LEAN_SRC_PATH',None)
E['LEAN_PATH']=':'.join(map(str,[OBJ]+base))
env_record=dict(tool=str(TOOL),cwd=str(CWD),LEAN_PATH=E['LEAN_PATH'],source_search_paths=list(map(str,search)),fresh_modules=list(FRESH),excluded_author_target_prefixes=[str(A/'resume-003/objects'),str(A/'resume-003/evidence/objects')],target_fallbacks=[],namespace_overlay='Only existing DifferentialGeometry prerequisite artifact symlinks to exact frozen objects; both new reference modules compile to own regular objects.')
save('environment.json',env_record); tracked.add(EV/'environment.json')
save('source-resolution.json',{n:str(p) for n,p in resolved.items()})
save('fresh-build-order.json',[n for n in order if n in FRESH])
save('cache-provenance.json',provenance)
save('prerequisite-coverage.json',dict(reused_count=len(provenance),matched_frozen_map=str(oldprov_path),matched_frozen_map_sha256=sha(oldprov_path),fresh_reference_reason='Each of the two unchanged reference modules is actually missing an object from every accepted BASE prefix.',fresh_reference_sources={n:dict(source=str(p),sha256=sha(p)) for n,p in REFS.items()},fresh_target_count=len(TARGETS),not_independently_rebuilt_modules=sorted(provenance)))
loader_code='''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
external=sorted({x for n,p in FRESH.items() for x in imports(p) if x not in FRESH})
prior_source=R/'PriorLoader.lean'; prior_source.write_text(''.join('import '+n+'\n' for n in external)+loader_code)
names='#['+', '.join('`'+n for n in FRESH)+']'
audit_source=R/'AllDeclarations.lean'; audit_source.write_text(''.join('import '+n+'\n' for n in FRESH)+loader_code+'''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if '''+names+'''.contains env.header.moduleNames[i.toNat]! then
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial declaration {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by declaration {n}"
        if ci matches .axiomInfo _ then throwError "New axiomatic declaration {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        count := count + 1
        liftIO <| IO.println s!"DECL\t{env.header.moduleNames[i.toNat]!}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
  if count == 0 then throwError "Empty declaration census"
''')
tracked.update([prior_source,audit_source])
hashes=lambda:{str(p):sha(p) for p in sorted(tracked)}
before=hashes(); save('hashes-before.json',before)
progress('frozen_sources_and_accepted_cache_locked',fresh_module_count=len(FRESH),resolved_header_count=len(resolved),reused_object_count=len(provenance),tracked_hash_count=len(before))
runs=[]
def run(stage,p,out=None):
    cmd=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(REFROOT if p in REFS.values() else A if p in TARGETS.values() else R),str(p)]
    if out:
        out.parent.mkdir(parents=True,exist_ok=True)
        assert not out.exists() and not out.is_symlink(),('nonfresh output',out)
        cmd+=['-o',str(out)]
    t=time.monotonic(); proc=subprocess.run(cmd,cwd=CWD,env=E,capture_output=True,text=True)
    log=proc.stdout+proc.stderr; (EV/(stage+'.log')).write_text(log)
    row=dict(stage=stage,command=cmd,exit_code=proc.returncode,diagnostic_bytes=len(log.encode()),warnings=log.count('warning:'),seconds=round(time.monotonic()-t,3))
    if out: row.update(output=str(out),source_sha256=sha(p),object_sha256=sha(out) if proc.returncode==0 else None)
    runs.append(row); save('runs.json',runs); print(stage,proc.returncode,row['warnings'],row['diagnostic_bytes'],flush=True)
    if proc.returncode: print(log,flush=True)
    assert proc.returncode==0 and 'error:' not in log,(stage,log)
    assert not row['warnings'],(stage,log)
    if out: assert not log,(stage,log)
    return log
def loaders(log):
    result={}
    for line in log.splitlines():
        cols=line.split('\t')
        if cols[0]=='LOAD':
            assert len(cols)==3 and cols[1] not in result,line
            result[cols[1]]=dict(selected_path=cols[2],physical_path=str(Path(cols[2]).resolve()),sha256=sha(cols[2]))
    return result
old=loaders(run('prior-loader',prior_source))
assert set(old)==set(resolved)-set(FRESH),('recursive source header versus native loader mismatch',set(old)^(set(resolved)-set(FRESH)))
for n,d in old.items():
    q=provenance[n]
    assert d['physical_path']==q['physical_object'] and d['sha256']==q['object_sha256'],('actual prior loader differs',n)
save('prior-loader.json',old)
for n in order:
    if n in FRESH:
        run(n,resolved[n],OBJ/(n.replace('.','/')+'.olean'))
        progress('fresh_whole_source_compiled',last_compiled_module=n,compiled_modules=[r['stage'] for r in runs if 'output' in r])
log=run('all-declarations',audit_source); loaded=loaders(log)
assert set(loaded)==set(resolved),('fresh source header versus native loader mismatch',set(loaded)^set(resolved))
for n,d in loaded.items():
    if n in FRESH:
        p=OBJ/(n.replace('.','/')+'.olean')
        assert Path(d['selected_path'])==p and not p.is_symlink() and Path(d['physical_path'])==p,('fresh target fallback',n,d)
    else: assert d==old[n],('native loader changed',n)
rows=[]
for line in log.splitlines():
    if not line.startswith('DECL\t'): continue
    _,m,n,i,p,a=line.split('\t')
    axes=[v.strip() for v in a.strip('[]').split(',') if v.strip()]
    assert set(axes)<={'propext','Classical.choice','Quot.sound'}
    rows.append(dict(module=m,name=n,internal=i=='true',private=p=='true',axioms=axes))
assert rows and len(rows)==len({r['name'] for r in rows}) and set(r['module'] for r in rows)==set(FRESH)
after=hashes(); save('hashes-after.json',after)
assert before==after,('read-only input drift',[p for p in before if before[p]!=after[p]])
save('actual-loader.json',loaded); save('all-compiled-declarations.json',rows)
save('compiled-owner-census.json',{n:[r for r in rows if r['module']==n] for n in FRESH})
sources={n:dict(source=str(p),sha256=sha(p)) for n,p in FRESH.items()}
save('source-sha256.json',sources)
(EV/'source-sha256.txt').write_text(''.join(d['sha256']+'  '+d['source']+'\n' for d in sources.values()))
result={
 'pass':True,'scope':'Independent whole-source/native-loader/kernel-axiom gate for the exact five frozen regular-slab mathematical sources plus only the two unchanged reference prerequisites actually lacking native objects.',
 'independent_nonauthor_review':True,'reviewer_authored_targets':[],
 'model':'gpt-6.1-sol','model_reasoning_effort':'max',
 'toolchain':subprocess.check_output([str(TOOL),'--version'],text=True).strip(),
 'sources':sources,'fresh_target_modules':list(TARGETS),'fresh_reference_modules':list(REFS),'fresh_module_count':len(FRESH),
 'all_compiled_declaration_count':len(rows),'compiled_counts':{n:sum(r['module']==n for r in rows) for n in FRESH},
 'target_compiled_declaration_count':sum(r['module'] in TARGETS for r in rows),'private_count':sum(r['private'] for r in rows),'internal_count':sum(r['internal'] for r in rows),
 'public_noninternal_count':sum(not(r['private'] or r['internal']) for r in rows),
 'all_owned_private_generated_public_declarations_audited':True,
 'audit_method':'Native Lean.collectAxioms for every env constant by native owner module; setExporting false; no name filtering. Independently rejects axiomInfo, unsafe, partial, implemented_by. Audit/loader commands execute without emitting object modules.',
 'allowed_axioms':['propext','Classical.choice','Quot.sound'],'observed_axioms':sorted({a for r in rows for a in r['axioms']}),
 'actual_header_count':len(loaded),'reused_old_object_count':len(old),'tracked_hash_count':len(before),'read_only_hashes_unchanged':before==after,
 'native_loader_prior_and_fresh_locked':True,'target_fallbacks':[],'whole_fresh_sources_zero_diagnostics':True,'warning_count':sum(r['warnings'] for r in runs),
 'source_header_resolution_exactly_matches_native_loader':True,'prior_input_coverage':'Every reused module source/path/hash and physical object/path/hash matches frozen resume-003 import provenance. This review does not re-prove those earlier prerequisites.',
 'flow_claim_reviewed_as_proved':False,'regular_slab_homeomorphism_claim_reviewed_as_proved':False,'original_poincare_theorem_complete':False,
 'runs':runs,'recorded_utc':datetime.now(timezone.utc).isoformat()}
save('native-verification.json',result)
progress('fresh_whole_sources_loader_and_all_declarations_pass',native_pass=True,all_compiled_declaration_count=len(rows),compiled_counts=result['compiled_counts'],tracked_hash_count=len(before))
print('NATIVE PASS',len(rows),'declarations',len(loaded),'headers',len(old),'reused',len(before),'locked hashes',flush=True)
