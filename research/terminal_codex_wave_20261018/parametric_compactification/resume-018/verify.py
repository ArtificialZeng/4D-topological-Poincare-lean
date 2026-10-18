"""Independent fresh16 gate for the exact original finite-cluster comparison.

Mechanical native loader/census/hash plumbing adapted from frozen worker017
and accepted periodic014. Source semantics are independently reviewed here.
No old proof is rebuilt or recensused. All writes are inside resume-018.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
R=Path(__file__).resolve().parent;ROOT=R.parents[3];WAVE=R.parent.parent
A=WAVE/'proper_joint_handles/resume-010';PEER=WAVE/'periodic_lift/resume-014'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';CWD=ROOT/'stable435/formal'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
rel=lambda p:str(Path(p).relative_to(ROOT))
save=lambda p,d:p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
def progress(m,**kw):
    d=read(R/'progress.json');d.update(status='in_progress',milestone=m,updated_utc=datetime.now(timezone.utc).isoformat(),**kw)
    save(R/'progress.json',d)
assert not (R/'objects').exists() and not (R/'evidence').exists()
controls={Path(__file__).resolve(),R/'semantic-read-source-snapshot.json',R/'SPEC.md',TOOL}
afp=A/'final-freeze.json';af=read(afp)
assert af['status']=='AUTHOR_BOUNDED_COMPLETE_FROZEN_PENDING_NONAUTHOR_REVIEW'
author_fixed={rel(A/n):h for n,h in af['sha256'].items()};author_fixed[rel(afp)]=sha(afp)
assert all(sha(ROOT/n)==h for n,h in author_fixed.items())
controls.update(ROOT/n for n in author_fixed)
av=read(A/'verification.json');assert av['author_complete'] and av['frozen'] and not av['independent_review']
math=read(A/'source-order.json');aux=['NativeClusterAxiomAudit','NativeClusterAuditCheck'];own=math+aux
assert len(math)==14 and {p.stem for p in A.glob('*.lean')}==set(own)
snapshot=read(R/'semantic-read-source-snapshot.json');cert=read(A/'source-sha256.json')
assert snapshot['all_whole_sources_read'] and set(snapshot['sources'])==set(own)
assert cert==av['sources']=={n+'.lean':snapshot['sources'][n]['sha256'] for n in own}
assert all(sha(A/(n+'.lean'))==cert[n+'.lean']==af['sha256'][n+'.lean'] for n in own)
prp=PEER/'root-acceptance.json';pr=read(prp);assert pr['status']=='ROOT_ACCEPTED'
for key,n in [('verification_sha256','verification.json'),('report_sha256','REPORT.md'),('final_freeze_sha256','FINAL_REVIEW_FREEZE.json')]:
    assert pr[key]==sha(PEER/n);controls.add(PEER/n)
pf=read(PEER/'FINAL_REVIEW_FREEZE.json');peer_fixed={**pf['sources'],**pf['artifacts']}
assert all(sha(ROOT/n)==h for n,h in peer_fixed.items())
controls.update(ROOT/n for n in peer_fixed);controls.add(prp)
pb=read(PEER/'hashes-before.json');pa=read(PEER/'hashes-after.json');assert pb==pa
bank={str((ROOT/n).resolve()):h for n,h in {**pa,**peer_fixed}.items()}
old=read(PEER/'mathematical-stage-loader.json');pheaders=read(PEER/'real-headers.json');pcfg=read(PEER/'environment.json')
assert pcfg['tool']==str(TOOL) and pcfg['cwd']==str(CWD) and pcfg['tool_sha256']==sha(TOOL)
controls.update([PEER/'hashes-before.json',PEER/'hashes-after.json',PEER/'real-headers.json',PEER/'mathematical-stage-loader.json',PEER/'environment.json'])
sources={n:A/(n+'.lean') for n in own}
for n,d in old.items():
    p=ROOT/pheaders[n];assert p.resolve()==(ROOT/d['source']).resolve() and sha(p)==d['source_sha256']
    assert str(p.resolve()) in bank and sha(p)==bank[str(p.resolve())]
    sources[n]=p
parserpath=ROOT/'research/build435stable/verify-current.py';controls.add(parserpath)
sp=importlib.util.spec_from_file_location('source_comment_parser',parserpath);parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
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
resolved={};headers={}
def resolve(n):
    if n in resolved:return
    p=sources[n];resolved[n]=p.resolve();headers[n]=imports(p)
    for d in headers[n]:resolve(d)
for n in own:
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',parser.without_comments(sources[n].read_text()))
    resolve(n)
assert set(resolved)-set(own)==set(old)
assert set(own).isdisjoint(old)
author_prov=read(A/'evidence/import-provenance.json');assert set(author_prov)==set(old)
base=list(map(Path,pcfg['LEAN_PATH'].split(':')));assert base[0]==PEER/'objects'
missing=[str(p) for p in base if not p.is_dir()];base=[p for p in base if p.is_dir()]
for p in base:
    assert 'development' not in str(p) and not p.is_relative_to(A)
    assert all(not p.is_relative_to(A.parent/('resume-'+n)) for n in ['003','004','005','006','007','008','009','010'])
    assert all(not (p/(n+'.olean')).exists() for n in own),('Target fallback',p)
tracked=set(resolved.values())|controls
cache={};traces=[]
for n,d in old.items():
    frag=Path(*n.split('.')).with_suffix('.olean');selected=next((p/frag for p in base if (p/frag).is_file()),None)
    assert selected and str(selected)==d['selected_path'] and str(selected.resolve())==d['physical_object'] and sha(selected)==d['sha256'],('Accepted loader drift',n)
    ap=author_prov[n];assert Path(ap['source']).resolve()==resolved[n] and ap['source_sha256']==d['source_sha256']
    assert Path(ap['physical_object']).resolve()==selected.resolve() and ap['object_sha256']==d['sha256']
    p=selected.resolve();family={p,*p.parent.glob(p.name+'.*'),*p.parent.glob(p.stem+'.ir*'),*p.parent.glob(p.stem+'.ilean'),*p.parent.glob(p.stem+'.trace')}
    family={x.resolve() for x in family if x.is_file()}
    for q in family:
        if str(q) not in bank:
            assert q.suffix=='.trace',('No accepted artifact receipt',n,q)
            traces.append(rel(q))
        else:assert sha(q)==bank[str(q)],('Accepted compiler artifact drift',n,q)
    tracked.update(family)
    cache[n]=dict(source=rel(resolved[n]),source_sha256=sha(resolved[n]),selected_path=str(selected),physical_object=str(p),sha256=sha(p),
        artifacts={rel(q):sha(q) for q in sorted(family)},exact_accepted_source_object_identity=True,author_final_dependency_pair_identical=True)
for d in [CWD,ROOT/'stable435/differential-geometry',*[p for p in (CWD/'.lake/packages').iterdir() if p.is_dir()]]:
    for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
        p=d/n
        if p.is_file():
            q=p.resolve();tracked.add(q)
            if str(q) in bank:assert sha(q)==bank[str(q)]
EV=R/'evidence';EV.mkdir();OBJ=R/'objects'
save(EV/'author-before.json',author_fixed)
save(R/'SOURCE_FREEZE.json',dict(recorded_utc=datetime.now(timezone.utc).isoformat(),sources=snapshot['sources'],mathematical_source_order=math,auditors=aux,
    author_final_freeze=rel(afp),author_final_freeze_sha256=sha(afp),author_verification_sha256=sha(A/'verification.json'),
    source_bodies_read_and_hash_matched=True,reviewer_authored_targets=[],root_acceptance_claimed=False))
tracked.add(R/'SOURCE_FREEZE.json')
save(EV/'accepted-prerequisite-pairs.json',cache)
save(EV/'accepted-receipt.json',dict(root_receipt=rel(prp),root_receipt_sha256=sha(prp),verification_sha256=pr['verification_sha256'],report_sha256=pr['report_sha256'],
    final_freeze_sha256=pr['final_freeze_sha256'],checked_accepted_frozen_files=len(peer_fixed),reused_pair_count=len(cache),
    newly_locked_trace_metadata_without_prior_proof_receipt=traces,trace_metadata_not_used_as_proof=True,old_libraries_rebuilt=False,old_declarations_reaudited=False))
save(EV/'real-headers.json',{n:dict(source=rel(p),imports=headers[n]) for n,p in resolved.items()})
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=':'.join(map(str,[OBJ,*base]))
save(EV/'environment.json',dict(tool=str(TOOL),tool_sha256=sha(TOOL),cwd=str(CWD),LEAN_PATH=env['LEAN_PATH'],
    authoritative_source_map='16 frozen sources + exact ROOT_ACCEPTED014 native mathematical-stage header map; no source search fallback',
    ignored_nonexistent_accepted_paths=missing,own_prefix_initially_absent=True,no_author_or_development_target_fallback=True))
tracked.add(EV/'environment.json')
loader='''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
external=sorted({d for n in own for d in headers[n] if d not in own})
prior=EV/'prior-loader.input';prior.write_text(''.join('import '+n+'\n' for n in external)+loader)
audit=EV/'independent-all-owned.input';audit.write_text('import NativeClusterAuditCheck\n'+loader+'''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #['''+', '.join('`'+n for n in own)+''']
  let mut counts := targets.map (fun _ => 0)
  for (name,info) in env.constants.toList do
    if let some i := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[i.toNat]!
      if let some slot := targets.idxOf? owner then
        let impl := (Lean.Compiler.getImplementedBy? env name).isSome
        if info.isAxiom || info.isUnsafe || info.isPartial || impl then throwError "Rejected declaration {name}"
        let axs ← collectAxioms name
        unless axs.all allowed.contains do throwError "Disallowed axioms {name}: {axs}"
        counts := counts.modify slot (·+1)
        liftIO <| IO.println s!"DECL\t{owner}\t{name}\t{name.isInternalDetail}\t{isPrivateName name}\t{axs}"
  for i in [:targets.size] do
    liftIO <| IO.println s!"OWNER\t{targets[i]!}\t{counts[i]!}"
''')
tracked.update([prior,audit])
hashes=lambda:{rel(p):sha(p) for p in sorted(tracked)}
print('Fixed inputs',len(tracked),'accepted pairs',len(cache),flush=True)
before=hashes();save(EV/'hashes-before.json',before)
progress('exact_accepted009_pairs_locked_fresh16_starting',accepted_prerequisite_pairs=len(cache),hash_lock_count=len(before),author_final_freeze_validated=True)
OBJ.mkdir();assert not list(OBJ.iterdir())
runs=[]
def run(stage,p,output=None):
    cmd=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000'];data=None
    if output:
        assert not output.exists();cmd+=['--root='+str(p.parent),str(p),'-o',str(output)]
    else:cmd+=['--stdin'];data=p.read_text()
    t=time.monotonic();q=subprocess.run(cmd,input=data,cwd=CWD,env=env,capture_output=True,text=True)
    log=q.stdout+q.stderr;(EV/(stage+'.log')).write_text(log)
    d=dict(stage=stage,command=cmd,exit_code=q.returncode,seconds=time.monotonic()-t,warning_count=log.count('warning:'),output_bytes=len(log.encode()),source_or_reader_sha256=sha(p))
    if output:d.update(output=rel(output),initially_absent=True,object_sha256=sha(output) if q.returncode==0 else None)
    else:d['reader_emits_no_object']=True
    runs.append(d);save(EV/'runs.json',runs);print(stage,q.returncode,len(log.encode()),flush=True)
    assert q.returncode==0 and 'error:' not in log and 'warning:' not in log,(stage,log[-15000:])
    if output and stage in math:assert not log
    return log
def loads(log,prefix='LOAD'):
    out={}
    for line in log.splitlines():
        if line.startswith(prefix+'\t'):
            _,n,p=line.split('\t');assert n not in out
            out[n]=dict(selected_path=p,physical_object=str(Path(p).resolve()),sha256=sha(p))
    return out
prior_loaded=loads(run('prior-loader',prior));assert set(prior_loaded)==set(cache)
for n,d in prior_loaded.items():assert d=={k:old[n][k] for k in ['selected_path','physical_object','sha256']},('Native accepted pair mismatch',n)
save(EV/'prior-loader.json',prior_loaded)
for i,n in enumerate(own):
    run(n,resolved[n],OBJ/(n+'.olean'))
    progress('fresh_whole_source_compiles_running',fresh_compiled=i+1,fresh_total=len(own),last_compiled=n)
fresh={rel(p):sha(p) for p in sorted(OBJ.iterdir()) if p.is_file()};save(EV/'fresh-artifacts-immediate.json',fresh)
log=run('independent-all-owned',audit);loaded=loads(log);assert set(loaded)==set(resolved)
for n,d in prior_loaded.items():assert loaded[n]==d
for n in own:assert loaded[n]['selected_path']==str(OBJ/(n+'.olean')) and not (OBJ/(n+'.olean')).is_symlink()
rows=[];counts={}
for line in log.splitlines():
    if line.startswith('DECL\t'):
        _,m,n,internal,private,axs=line.split('\t');axs=[s.strip() for s in axs.strip('[]').split(',') if s.strip()]
        assert set(axs)<={'propext','Classical.choice','Quot.sound'}
        rows.append(dict(module=m,name=n,internal=internal=='true',private=private=='true',axioms=axs))
    elif line.startswith('OWNER\t'):
        _,n,c=line.split('\t');counts[n]=int(c)
assert len(rows)==len({d['name'] for d in rows})==sum(counts.values()) and set(counts)==set(own)
assert all(counts[n]==sum(d['module']==n for d in rows) for n in own)
save(EV/'compiled-declarations.json',rows);save(EV/'owner-counts.json',counts);save(EV/'actual-loader.json',loaded)
save(EV/'actual-loader-provenance.json',{n:dict(**d,source=rel(resolved[n]),source_sha256=sha(resolved[n])) for n,d in loaded.items()})
save(EV/'author-census-comparison.json',dict(independent_math_count=sum(counts[n] for n in math),author_math_count=av['own_math_declaration_count'],
    module_counts_match_author={n:counts[n]==av['compiled_counts'][n] for n in math},
    native_measured_auditor_counts={n:counts[n] for n in aux},counts_were_measured_not_forced=True))
(R/'ALL_OWNED_DECLARATIONS.tsv').write_text('module\tname\tinternal\tprivate\taxioms\n'+''.join('\t'.join([d['module'],d['name'],str(d['internal']),str(d['private']),','.join(d['axioms'])])+'\n' for d in rows))
assert all(sha(ROOT/n)==h for n,h in fresh.items())
after=hashes();save(EV/'hashes-after.json',after);assert before==after
save(EV/'author-after.json',{n:sha(ROOT/n) for n in author_fixed});assert read(EV/'author-after.json')==author_fixed
version=subprocess.check_output([str(TOOL),'--version'],text=True).strip();assert version==pcfg['toolchain']
save(EV/'native-verification.json',dict(status='INDEPENDENT_NATIVE_PASS_SEMANTIC_FINALIZATION_PENDING',model='gpt-6.1-sol',model_reasoning_effort='max',
    toolchain=version,fresh_whole_sources=len(own),fresh_mathematical_sources=len(math),fresh_auditor_sources=len(aux),
    all_owned_math=sum(counts[n] for n in math),all_owned_auditors=sum(counts[n] for n in aux),owner_counts=counts,
    public_count=sum(not d['internal'] and not d['private'] for d in rows),private_count=sum(d['private'] for d in rows),
    internal_includes_private=sum(d['internal'] for d in rows),generated_nonprivate_count=sum(d['internal'] and not d['private'] for d in rows),
    axioms=sorted({a for d in rows for a in d['axioms']}),strict_native_std3_safety=True,all_owned_private_generated_and_auditors=True,
    native_setExporting_false=True,no_own_axioms_unsafe_partial_implemented_by=True,source_no_sorry_admit_or_forbidden_forms=True,
    mathematical_whole_sources_zero_diagnostics=True,auditors_zero_diagnostics_informational_output_preserved=True,
    actual_loader_count=len(loaded),accepted_prerequisite_pairs=len(prior_loaded),real_headers_equal_loader_set=True,
    no_author_or_development_target_fallback=True,source_object_family_locks_unchanged=True,hash_lock_count=len(before),
    author_frozen_artifacts_unchanged=True,accepted_peer_frozen_artifacts_unchanged=True,old_libraries_rebuilt=False,old_declarations_reaudited=False,
    reviewer_authored_targets=[],independent_mathematical_review=True,root_acceptance_claimed=False,canonical_integration_performed=False,
    finite_lower_handle_adjunction_proved=False,full_finite_handle_attachment_proved=False,original_poincare_complete=False,
    write_scope='resume-018 only',recorded_utc=datetime.now(timezone.utc).isoformat()))
progress('fresh16_native_all_owned_std3_pass_semantic_report_finalizing',all_owned_math=sum(counts[n] for n in math),auditor_counts={n:counts[n] for n in aux},actual_loader_count=len(loaded))
print('INDEPENDENT NATIVE PASS',sum(counts.values()),counts,len(loaded),flush=True)
