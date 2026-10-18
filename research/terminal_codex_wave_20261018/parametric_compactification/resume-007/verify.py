"""Independent nonauthor gate for seven frozen native local-dynamics modules.
Read-only accepted resume-006 field objects are preferred. All writes stay in resume-007.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json, os, re, subprocess, sys, time
sys.dont_write_bytecode=True
R=Path(__file__).resolve().parent; W=R.parent; ROOT=W.parents[2]
A=W.parent/'proper_joint_handles'; AR=A/'resume-004'; PRIOR=W/'resume-006'
EV=R/'evidence'; EV.mkdir(exist_ok=False)
OBJ=R/'objects'; OBJ.mkdir(exist_ok=False)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(name,value): (EV/name).write_text(json.dumps(value,indent=2,ensure_ascii=False)+'\n')
def progress(milestone,**kw):
    (R/'progress.json').write_text(json.dumps(dict(status='in_progress',milestone=milestone,model='gpt-6.1-sol',reasoning_effort='max',reviewer_authored_targets=[],write_scope='resume-007 only',original_poincare_theorem_complete=False,updated_utc=datetime.now(timezone.utc).isoformat(),**kw),indent=2)+'\n')
freeze=json.loads((R/'SOURCE_FREEZE.json').read_text())
TARGETS={n:Path(d['source']) for n,d in freeze['sources'].items()}
assert len(TARGETS)==7
av=json.loads((AR/'verification.json').read_text()); ah=json.loads((AR/'source-sha256.json').read_text())
assert av['pass'] and av['status']=='verified' and set(av['compiled_counts'])==set(TARGETS)
assert sha(AR/'verification.json')==freeze['author_finalization']['verification_sha256']
assert sha(AR/'HANDOFF.md')==freeze['author_finalization']['handoff_sha256']
assert sha(AR/'source-sha256.json')==freeze['author_finalization']['source_manifest_sha256']
for name,h in ah.items(): assert sha(AR/name)==h==av['sources'][name],('author final source changed',name)
accept=json.loads((PRIOR/'root-acceptance.json').read_text())
pv=json.loads((PRIOR/'verification.json').read_text())
assert accept['status']=='ROOT_ACCEPTED_BOUNDED_SCOPE' and pv['pass']
assert accept['verification_sha256']==sha(PRIOR/'verification.json')
assert accept['report_sha256']==sha(PRIOR/'REPORT.md')
prior_fresh=json.loads((PRIOR/'evidence/fresh-object-artifacts.json').read_text())
prior_cache=json.loads((PRIOR/'evidence/cache-provenance.json').read_text())
authorprov_path=AR/'evidence/import-provenance.json'
authorprov=json.loads(authorprov_path.read_text())
cfg_path=AR/'environment.json'; cfg=json.loads(cfg_path.read_text())
TOOL=Path(cfg['tool']); CWD=Path(cfg['cwd']); REFROOT=ROOT/'stable435/differential-geometry'
# The current author's development and fresh target outputs are never in LEAN_PATH.
# Replace the author field prefix by the independently rebuilt, root-accepted one.
base=[PRIOR/'objects']+[Path(p) for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(AR) and not Path(p).is_relative_to(A/'resume-003')]
assert all(not p.is_relative_to(AR) and not p.is_relative_to(A/'resume-003') for p in base)
parser_path=ROOT/'research/build435stable/verify-current.py'
spec=importlib.util.spec_from_file_location('header_parser',parser_path)
parser=importlib.util.module_from_spec(spec); spec.loader.exec_module(parser)
def imports(p):
    out=[];pre=False
    for raw in parser.without_comments(p.read_text()).splitlines():
        line=raw.strip()
        if not line or line=='module':continue
        if line=='prelude':pre=True;continue
        m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
        if not m:break
        out+=m[1].split()
    if not pre and 'Init' not in out:out.insert(0,'Init')
    return out
search=[AR,A]+list(map(Path,cfg['source_search_paths']))
resolved={};order=[]
def visit(n):
    if n in resolved:return
    f=Path(*n.split('.')).with_suffix('.lean')
    p=TARGETS.get(n) or next((d/f for d in search if (d/f).is_file()),None)
    assert p,('unresolved source',n)
    resolved[n]=p.resolve()
    for dep in imports(p):visit(dep)
    order.append(n)
for n in TARGETS:visit(n)
def prior_object(n):
    f=Path(*n.split('.')).with_suffix('.olean')
    return next((d/f for d in base if (d/f).is_file()),None)
REFS={}
for n,p in resolved.items():
    if n in TARGETS:
        assert prior_object(n) is None,('current target fallback object available',n)
        assert sha(p)==freeze['sources'][n]['sha256']
    elif prior_object(n) is None:
        assert p.is_relative_to(REFROOT),('missing nonreference accepted prerequisite',n,p)
        REFS[n]=p
FRESH=dict(TARGETS);FRESH.update(REFS)
for n,p in FRESH.items():
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',parser.without_comments(p.read_text())),('forbidden fresh source token',n)
tracked=set(resolved.values())|{TOOL,parser_path,cfg_path,Path(__file__).resolve(),R/'SOURCE_FREEZE.json'}
for d,names in [(AR,['HANDOFF.md','verification.json','source-sha256.json','source-sha256.txt','verify004.py','SPEC.md','GAP.md','environment.json','exit.json']),
                (A/'resume-003',['HANDOFF.md','verification.json','source-sha256.json','source-sha256.txt','environment.json','evidence/import-provenance.json']),
                (PRIOR,['root-acceptance.json','verification.json','REPORT.md','HANDOFF.md','SOURCE_FREEZE.json','source-sha256.json','reference-source-sha256.json','FINAL_FREEZE.json','evidence/fresh-object-artifacts.json','evidence/cache-provenance.json','evidence/native-verification.json','evidence/actual-loader.json'])]:
    for name in names:
        p=d/name
        if p.is_file():tracked.add(p)
tracked.add(authorprov_path)
tracked.update(AR/name for name in ah)
provenance={};reuse_independent=[]
for n,p in sorted(resolved.items()):
    if n in FRESH:continue
    assert n in authorprov,('not covered by frozen author prerequisite receipt',n)
    old=authorprov[n];logical=prior_object(n);physical=logical.resolve()
    sh=sha(p);oh=sha(physical)
    assert old['source']==str(p) and old['source_sha256']==sh,('source receipt mismatch',n)
    assert old['object_sha256']==oh,('author prerequisite object hash mismatch',n)
    if n in prior_fresh:
        receipt=prior_fresh[n]
        assert p==Path(receipt['source']['source']) and sh==receipt['source']['sha256']
        assert physical==Path(receipt['compiled_object']) and receipt['artifacts'][str(physical)]==oh
        origin='Root-accepted independent resume-006 fresh field/reference artifact; exact bytes also match author prerequisite receipt.'
        reuse_independent.append(n)
    else:
        assert physical==Path(old['physical_object']).resolve(),('old object physical path mismatch',n)
        if n in prior_cache:
            q=prior_cache[n]
            assert q['source']==str(p) and q['source_sha256']==sh
            assert q['physical_object']==str(physical) and q['object_sha256']==oh
            origin='Exact old prerequisite also locked in root-accepted resume-006 cache receipt.'
        else:
            origin='Exact accepted old prerequisite from frozen author resume-004 receipt; not re-proved here.'
    artifacts=sorted(set([physical]+list(physical.parent.glob(physical.name+'.*'))+list(physical.parent.glob(physical.stem+'.ir*'))+list(physical.parent.glob(physical.stem+'.ilean'))))
    tracked.update(a.resolve() for a in artifacts)
    provenance[n]=dict(source=str(p),source_sha256=sh,logical_object=str(logical),physical_object=str(physical),object_sha256=oh,origin=origin,artifacts=[str(a) for a in artifacts])
    # Namespace roots are selected as units. Expose only exact locked old artifacts.
    if n.startswith('DifferentialGeometry.'):
        dest=OBJ/(n.replace('.','/')+'.olean');dest.parent.mkdir(parents=True,exist_ok=True)
        for artifact in artifacts:
            link=dest.parent/artifact.name
            assert not link.exists() and not link.is_symlink(),('overlay conflict',link)
            link.symlink_to(artifact)
assert set(reuse_independent)==set(prior_fresh),('not all accepted field/reference artifacts reused',reuse_independent)
for d in [ROOT/'stable435/formal',REFROOT]+[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
    for fn in ['lean-toolchain','lake-manifest.json','lakefile.toml','lakefile.lean']:
        if (d/fn).is_file():tracked.add((d/fn).resolve())
E=os.environ.copy();E.pop('LEAN_SYSROOT',None);E.pop('LEAN_SRC_PATH',None)
E['LEAN_PATH']=':'.join(map(str,[OBJ]+base))
save('environment.json',dict(tool=str(TOOL),cwd=str(CWD),LEAN_PATH=E['LEAN_PATH'],source_search_paths=list(map(str,search)),excluded_author_target_directory=str(AR),excluded_author_field_prefix=str(A/'resume-003'),preferred_root_accepted_field_prefix=str(PRIOR/'objects'),target_fallbacks=[],fresh_reference_modules=list(REFS)))
tracked.add(EV/'environment.json')
save('source-resolution.json',{n:str(p) for n,p in resolved.items()})
save('fresh-build-order.json',[n for n in order if n in FRESH])
save('cache-provenance.json',provenance)
save('exact-prior-input-coverage.json',dict(author_frozen_receipt=str(authorprov_path),author_receipt_sha256=sha(authorprov_path),author_receipt_module_count=len(authorprov),reused_module_count=len(provenance),all_reused_modules_source_and_object_hash_match_author_receipt=True,independently_rebuilt_root_accepted_field_reference_modules=sorted(reuse_independent),also_matching_prior_root_accepted_cache_count=sum(n in prior_cache for n in provenance),fresh_reference_modules={n:dict(source=str(p),sha256=sha(p)) for n,p in REFS.items()},fresh_reference_policy='Fresh only transitive reference sources whose object is absent from every accepted prefix.',not_reproved_here='All reused earlier prerequisite proofs; this gate only freshly compiles and audits the seven current targets and any actually missing reference sources.'))
loader_code='''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
external=sorted({d for n,p in FRESH.items() for d in imports(p) if d not in FRESH})
prior_source=R/'PriorLoader.lean';prior_source.write_text(''.join('import '+n+'\n' for n in external)+loader_code)
names='#['+', '.join('`'+n for n in FRESH)+']'
audit_source=R/'AllDeclarations.lean';audit_source.write_text(''.join('import '+n+'\n' for n in FRESH)+loader_code+'''open Lean Elab Command in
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
progress('seven_source_semantic_read_done_accepted_cache_matched_snapshot_running',semantic_blockers=[],reused_module_count=len(provenance),fresh_missing_reference_count=len(REFS))
before=hashes();save('hashes-before.json',before)
runs=[]
def run(stage,p,out=None):
    cmd=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(REFROOT if p in REFS.values() else AR if p in TARGETS.values() else R),str(p)]
    if out:
        out.parent.mkdir(parents=True,exist_ok=True)
        assert not out.exists() and not out.is_symlink(),('nonempty fresh output',out)
        cmd+=['-o',str(out)]
    t=time.monotonic();q=subprocess.run(cmd,cwd=CWD,env=E,capture_output=True,text=True)
    log=q.stdout+q.stderr;(EV/(stage+'.log')).write_text(log)
    row=dict(stage=stage,command=cmd,exit_code=q.returncode,warnings=log.count('warning:'),output_bytes=len(log.encode()),seconds=round(time.monotonic()-t,3))
    if out:row.update(source_sha256=sha(p),output=str(out),object_sha256=sha(out) if q.returncode==0 else None)
    runs.append(row);save('runs.json',runs);print(stage,q.returncode,row['warnings'],row['output_bytes'],flush=True)
    if q.returncode:print(log,flush=True)
    assert q.returncode==0 and 'error:' not in log,(stage,log)
    assert row['warnings']==0,(stage,log)
    if out:assert not log,(stage,log)
    return log
def loaders(log):
    rows={}
    for line in log.splitlines():
        x=line.split('\t')
        if x[0]=='LOAD':
            assert len(x)==3 and x[1] not in rows,line
            rows[x[1]]=dict(selected_path=x[2],physical_path=str(Path(x[2]).resolve()),sha256=sha(x[2]))
    return rows
old=loaders(run('prior-loader',prior_source))
assert set(old)==set(resolved)-set(FRESH),('source header vs native prior loader mismatch',set(old)^(set(resolved)-set(FRESH)))
for n,d in old.items():
    p=provenance[n]
    assert d['physical_path']==p['physical_object'] and d['sha256']==p['object_sha256'],('actual prior loader mismatch',n)
save('prior-loader.json',old)
for n in order:
    if n in FRESH:
        run(n,resolved[n],OBJ/(n.replace('.','/')+'.olean'))
        progress('fresh_whole_source_compiled',last_compiled_module=n,compiled_modules=[x['stage'] for x in runs if 'output' in x])
log=run('all-declarations',audit_source);loaded=loaders(log)
assert set(loaded)==set(resolved),('source header vs native fresh loader mismatch',set(loaded)^set(resolved))
for n,d in loaded.items():
    if n in FRESH:
        p=OBJ/(n.replace('.','/')+'.olean')
        assert Path(d['selected_path'])==p and Path(d['physical_path'])==p and not p.is_symlink(),('target fallback',n)
        assert next(x['object_sha256'] for x in runs if x['stage']==n)==d['sha256'],('fresh object changed since compile',n)
    else:assert d==old[n],('prior loader changed',n)
rows=[]
for line in log.splitlines():
    if line.startswith('DECL\t'):
        _,m,n,i,p,a=line.split('\t');axs=[x.strip() for x in a.strip('[]').split(',') if x.strip()]
        assert set(axs)<={'propext','Classical.choice','Quot.sound'}
        rows.append(dict(module=m,name=n,internal=i=='true',private=p=='true',axioms=axs))
assert rows and len(rows)==len({r['name'] for r in rows}) and set(r['module'] for r in rows)==set(FRESH)
after=hashes();save('hashes-after.json',after)
assert before==after,('read-only source/object/config/receipt drift',[p for p in before if before[p]!=after[p]])
save('actual-loader.json',loaded);save('all-compiled-declarations.json',rows)
save('compiled-owner-census.json',{n:[r for r in rows if r['module']==n] for n in FRESH})
objects={}
for row in runs:
    if 'output' in row:
        p=Path(row['output']);family=sorted(set([p]+list(p.parent.glob(p.name+'.*'))+list(p.parent.glob(p.stem+'.ir*'))+list(p.parent.glob(p.stem+'.ilean'))))
        assert all(not f.is_symlink() for f in family)
        objects[row['stage']]=dict(source=str(FRESH[row['stage']]),source_sha256=sha(FRESH[row['stage']]),artifacts={str(f):sha(f) for f in family})
save('fresh-object-artifacts.json',objects)
result=dict(pass_=True,status='PASS',scope='Independent seven-source bounded native local-dynamics kernel/loader/source gate.',independent_nonauthor_review=True,reviewer_authored_targets=[],model='gpt-6.1-sol',model_reasoning_effort='max',toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),sources={n:dict(source=str(p),sha256=sha(p)) for n,p in FRESH.items()},fresh_target_modules=list(TARGETS),fresh_reference_modules=list(REFS),fresh_module_count=len(FRESH),all_compiled_declaration_count=len(rows),compiled_counts={n:sum(r['module']==n for r in rows) for n in FRESH},private_count=sum(r['private'] for r in rows),internal_count=sum(r['internal'] for r in rows),public_noninternal_count=sum(not(r['private'] or r['internal']) for r in rows),all_owned_private_generated_public_declarations_audited=True,audit_method='Native Lean.collectAxioms for every constant owned by fresh modules, setExporting false and no declaration-name filtering. Reject axiomInfo, unsafe, partial, implemented_by, and any axiom outside std3. Auxiliary run_cmd files execute without producing object modules.',allowed_axioms=['propext','Classical.choice','Quot.sound'],observed_axioms=sorted({a for r in rows for a in r['axioms']}),actual_header_count=len(loaded),reused_old_object_count=len(old),tracked_hash_count=len(before),read_only_hashes_unchanged=True,native_loader_prior_and_fresh_locked=True,preferred_root_accepted_field_reference_modules=sorted(reuse_independent),target_fallbacks=[],whole_fresh_sources_zero_diagnostics=True,warning_count=sum(r['warnings'] for r in runs),source_header_resolution_exactly_matches_native_loader=True,author_finalization_checked=True,original_poincare_theorem_complete=False,root_integration_claimed=False,runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat())
result['pass']=result.pop('pass_');save('native-verification.json',result)
progress('fresh_seven_whole_sources_native_loader_and_all_declarations_pass',native_pass=True,compiled_declaration_count=len(rows),fresh_missing_reference_count=len(REFS),tracked_hash_count=len(before))
print('NATIVE PASS',len(FRESH),'fresh modules;',len(rows),'declarations;',len(loaded),'headers;',len(old),'reused;',len(before),'unchanged hashes',flush=True)
