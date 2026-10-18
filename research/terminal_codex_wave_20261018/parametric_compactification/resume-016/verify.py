"""Fresh author gate for the uniform local time producer.

Only the new complete source is compiled. Exact root-accepted ambient and
fiber peer families are reused. Mechanical audit/loader plumbing follows
this worker's frozen resume-015 runner; old declarations are not recensused.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,os,re,subprocess,sys,time
sys.dont_write_bytecode=True
R=Path(__file__).resolve().parent;ROOT=R.parents[3]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
rel=lambda p:str(Path(p).relative_to(ROOT))
def full(p,base=ROOT):
    p=Path(p)
    if p.is_absolute():return p
    return ROOT/p if str(p).startswith(('research/','stable435/','toolchains/')) else base/p
def progress(m,**kw):
    d=dict(status='in_progress',milestone=m,model='gpt-6.1-sol',model_reasoning_effort='max',
        write_scope='resume-016 only',original_poincare_complete=False,updated_utc=datetime.now(timezone.utc).isoformat(),**kw)
    for n in ['PROGRESS.json','progress.json']:(R/n).write_text(json.dumps(d,indent=2)+'\n')
config=read(R/'PREREQUISITES.json')
controls={Path(__file__).resolve(),R/'PREREQUISITES.json',R/'SOURCE_FREEZE.json',R/'source-sha256.txt'}
def pack(path):
    # All guards precede creation of final outputs or evidence.
    rec=read(path/'root-acceptance.json');assert rec['status']=='ROOT_ACCEPTED'
    vf=next((path/n for n in ['verification.json','evidence/verification.json']
        if (path/n).is_file() and sha(path/n)==rec['verification_sha256']),None)
    ff=next((path/n for n in ['FINAL_REVIEW_FREEZE.json','FINAL_FREEZE.json','FINAL_ARTIFACT_FREEZE.json']
        if (path/n).is_file() and sha(path/n)==rec['final_freeze_sha256']),None)
    assert vf and ff,('exact accepted verification/final freeze missing',path)
    frozen=read(ff);inv=frozen.get('files',frozen.get('artifacts'));assert inv
    for n,h in inv.items():
        p=full(n,path);assert sha(p)==(h['sha256'] if isinstance(h,dict) else h),('frozen peer drift',path,n)
        controls.add(p.resolve())
    for n,d in frozen.get('accepted_symlinks',{}).items():
        p=full(n,path);assert p.is_symlink() and p.resolve()==Path(d['target']).resolve() and sha(p)==d['sha256']
    header_path=path/'evidence/real-headers.json';loader_path=path/'evidence/actual-loader.json'
    after_path=path/'evidence/hashes-after.json';before_path=path/'evidence/hashes-before.json'
    assert read(after_path)==read(before_path)
    bank={str(full(n).resolve()):h for n,h in read(after_path).items()}
    for n,h in inv.items():bank[str(full(n,path).resolve())]=h['sha256'] if isinstance(h,dict) else h
    controls.update([path/'root-acceptance.json',vf,ff,header_path,loader_path,after_path,before_path,path/'evidence/environment.json'])
    return dict(path=path,receipt=rec,verification=vf,freeze=ff,inventory=inv,bank=bank,
        headers=read(header_path),loader=read(loader_path),environment=read(path/'evidence/environment.json'))
am=pack(ROOT/config['ambient_peer']);tf=pack(ROOT/config['fiber_peer'])
sf=read(R/'SOURCE_FREEZE.json');own=list(sf['sources']);assert own==['UniformLocalTimeExtension'] and sf['source_bodies_stopped']
assert all(sha(full(d['source']))==d['sha256'] for d in sf['sources'].values())
sources={};expected={};accepted_hashes={}
for p in [am,tf]:
    for n,h in p['headers'].items():
        src=full(h['source'] if isinstance(h,dict) else h)
        assert src.is_file() and str(src.resolve()) in p['bank'] and sha(src)==p['bank'][str(src.resolve())],('unaccepted source',n)
        obj=p['loader'][n]
        if n in sources:
            assert sources[n].resolve()==src.resolve() and expected[n]['resolved_path']==obj['resolved_path'] and expected[n]['sha256']==obj['sha256'],('conflicting accepted pair',n)
        else:sources[n]=src;expected[n]=obj
    for n,h in p['bank'].items():
        if n in accepted_hashes:assert accepted_hashes[n]==h,('conflicting accepted artifact',n)
        accepted_hashes[n]=h
for n,h in config['required_sources'].items():assert n in sources and sha(sources[n])==h
assert sha(full(sf['parameter_fiber']['source']))==sf['parameter_fiber']['sha256']
for d in sf['ambient_author_source_freeze']['sources'].values():assert sha(full(d['source']))==d['sha256']
assert sha(full(sf['ambient_author_source_freeze']['path']))==sf['ambient_author_source_freeze']['sha256']
assert sha(full(sf['parameter_fiber']['author_freeze']))==sf['parameter_fiber']['author_freeze_sha256']
controls.update([full(sf['ambient_author_source_freeze']['path']),full(sf['parameter_fiber']['author_freeze'])])
body_snapshot=R/'development/BODY_FREEZE.json';assert not body_snapshot.exists()
body_snapshot.write_bytes((R/'SOURCE_FREEZE.json').read_bytes())
sf.update(status='AUTHOR_SOURCE_FROZEN_EXACT_ACCEPTED_PREREQUISITES',development_only=False,final_gate_started=True,
    accepted_root_receipts={p['path'].name:sha(p['path']/'root-acceptance.json') for p in [am,tf]},gate_started_utc=datetime.now(timezone.utc).isoformat())
(R/'SOURCE_FREEZE.json').write_text(json.dumps(sf,indent=2)+'\n')
EV=R/'evidence';EV.mkdir(exist_ok=False)
OBJ=R/'objects';OBJ.mkdir(exist_ok=False);assert not list(OBJ.iterdir())
save=lambda n,d:(EV/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
cfg=am['environment'];TOOL=Path(cfg['tool']);CWD=Path(cfg['cwd'])
assert TOOL==ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean' and CWD==ROOT/'stable435/formal'
assert tf['environment']['tool']==str(TOOL) and tf['environment']['cwd']==str(CWD)
paths=[OBJ,*map(Path,cfg['LEAN_PATH'].split(':'))]
fiber_objects=tf['path']/'evidence/objects'
if fiber_objects not in paths:paths.insert(2,fiber_objects)
assert all(p.is_dir() and 'development' not in str(p) for p in paths)
assert all(not (p/(own[0]+'.olean')).exists() for p in paths)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=':'.join(map(str,paths))
save('environment.json',dict(tool=str(TOOL),cwd=str(CWD),LEAN_PATH=env['LEAN_PATH'],
    authoritative_source_map='One new source plus exact accepted peer recursive real-header maps; no source search fallback',
    own_output_initially_empty=True,development_and_author_new_target_fallback_excluded=True))
parserpath=ROOT/'research/build435stable/verify-current.py'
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
resolved={};headers={};order=[]
def resolve(n):
    if n in resolved:return
    p=full(sf['sources'][n]['source']) if n in own else sources[n]
    resolved[n]=p.resolve();headers[n]=imports(p)
    for d in headers[n]:resolve(d)
    order.append(n)
for n in own:
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',parser.without_comments(full(sf['sources'][n]['source']).read_text()))
    resolve(n)
assert not any(n in resolved for n in ['TimeCoverAssembly','TimeClamp','FiniteParameterPasting','RecenteredLocalAmbientExtension','ParametricNormalization'])
tracked=set(resolved.values())|controls|{TOOL,parserpath,EV/'environment.json'}
matched={}
for n in order:
    if n in own:continue
    d=expected[n];p=Path(d['resolved_path']);assert sha(p)==d['sha256']
    family={p,*p.parent.glob(p.name+'.*'),*p.parent.glob(p.stem+'.ir*'),*p.parent.glob(p.stem+'.ilean')}
    family={q.resolve() for q in family if q.is_file()}
    assert all(str(q) in accepted_hashes and sha(q)==accepted_hashes[str(q)] for q in family),('unaccepted object companion',n)
    tracked.update(family)
    matched[n]=dict(source=rel(resolved[n]),source_sha256=sha(resolved[n]),accepted_loader=d,
        artifacts={rel(q):sha(q) for q in sorted(family)},exact_root_accepted_pair=True,reused_readonly_not_rebuilt=True)
save('accepted-prerequisite-pairs.json',matched)
save('prerequisite-receipts.json',{label:dict(root_receipt=rel(p['path']/'root-acceptance.json'),root_receipt_sha256=sha(p['path']/'root-acceptance.json'),
    verification_sha256=sha(p['verification']),final_freeze_sha256=sha(p['freeze']),checked_regular_artifacts=len(p['inventory'])) for label,p in [('ambient',am),('fiber',tf)]})
save('real-headers.json',{n:dict(source=rel(resolved[n]),imports=headers[n]) for n in order})
loader='''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
prior=EV/'prior-loader.input';prior.write_text('import LocalAmbientExtensionInOpen\nimport ParameterFibers\n'+loader)
audit=EV/'all-owned.input';audit.write_text('import UniformLocalTimeExtension\n'+loader+'''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if m == `UniformLocalTimeExtension then
        if ci.isAxiom then throwError "Own axiom {n}"
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        count := count + 1
        liftIO <| IO.println s!"DECL\t{m}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
  liftIO <| IO.println s!"OWNER\tUniformLocalTimeExtension\t{count}"
''')
signature=EV/'signature.input';signature.write_text('import UniformLocalTimeExtension\n#check @LashofUniformLocalTime.exists_uniform_local_time_extension\n')
tracked.update([prior,audit,signature])
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry',*[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir()]]:
    for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
        if (d/n).is_file():tracked.add((d/n).resolve())
hashes=lambda:{rel(p):sha(p) for p in sorted(tracked)}
print('Exact accepted prerequisite pairs',len(matched),'Hash locks',len(tracked),flush=True)
before=hashes();save('hashes-before.json',before)
progress('accepted_prerequisites_locked_fresh_gate_running',development_only=False,matched_pairs=len(matched),hash_locks=len(before))
runs=[]
def run(stage,p,output=None):
    cmd=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000']
    if output:
        assert not output.exists() and not output.is_symlink()
        cmd+=['--root='+str(R),str(p),'-o',str(output)];data=None
    else:cmd+=['--stdin'];data=p.read_text()
    t=time.monotonic();q=subprocess.run(cmd,input=data,cwd=CWD,env=env,capture_output=True,text=True)
    log=q.stdout+q.stderr;(EV/(stage+'.log')).write_text(log)
    row=dict(stage=stage,command=cmd,exit_code=q.returncode,warning_count=log.count('warning:'),output_bytes=len(log.encode()),seconds=time.monotonic()-t)
    if output:row.update(output=str(output),initially_absent=True,source_sha256=sha(p),object_sha256=sha(output) if q.returncode==0 else None)
    else:row.update(input_sha256=sha(p),reader_emits_no_object=True)
    runs.append(row);save('runs.json',runs);print(stage,q.returncode,len(log.encode()),flush=True)
    assert q.returncode==0 and 'warning:' not in log and 'error:' not in log,(stage,log[-20000:])
    if output:assert not log
    return log
def loads(log):
    out={}
    for line in log.splitlines():
        if line.startswith('LOAD\t'):
            _,n,p=line.split('\t');assert n not in out
            out[n]=dict(selected_path=p,resolved_path=str(Path(p).resolve()),sha256=sha(p))
    return out
old=loads(run('prior-loader',prior));assert set(old)==set(matched)
for n,d in old.items():assert d['resolved_path']==expected[n]['resolved_path'] and d['sha256']==expected[n]['sha256'],('accepted loader drift',n)
save('prior-loader.json',old)
module=own[0];obj=OBJ/(module+'.olean');run('compile-'+module,resolved[module],obj)
fresh={rel(p):sha(p) for p in sorted(OBJ.iterdir()) if p.is_file()};save('fresh-artifacts-immediate.json',fresh)
progress('fresh_whole_source_0diag_all_owned_audit_running',development_only=False,fresh_object=str(obj))
log=run('all-owned',audit);loaded=loads(log);assert set(loaded)==set(resolved)
for n,d in old.items():assert loaded[n]==d
assert loaded[module]['selected_path']==str(obj) and not obj.is_symlink()
decl=[];owners={}
for line in log.splitlines():
    if line.startswith('DECL\t'):
        _,m,n,i,pr,a=line.split('\t');axs=[x.strip() for x in a.strip('[]').split(',') if x.strip()]
        assert set(axs)<={'propext','Classical.choice','Quot.sound'}
        decl.append(dict(module=m,name=n,internal=i=='true',private=pr=='true',axioms=axs))
    elif line.startswith('OWNER\t'):
        _,m,c=line.split('\t');owners[m]=int(c)
assert decl and len(decl)==len({d['name'] for d in decl})==owners[module] and set(owners)==set(own)
save('actual-loader.json',loaded);save('compiled-declarations.json',decl);save('compiled-owner-counts.json',owners)
(R/'ALL_OWNED_DECLARATIONS.tsv').write_text('module\tname\tinternal\tprivate\taxioms\n'+''.join('\t'.join([d['module'],d['name'],str(d['internal']),str(d['private']),','.join(d['axioms'])])+'\n' for d in decl))
run('signature',signature)
assert all(sha(ROOT/n)==h for n,h in fresh.items())
after=hashes();save('hashes-after.json',after);assert before==after
version=subprocess.check_output([str(TOOL),'--version'],text=True).strip()
assert version=='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
save('native-verification.json',dict(status='AUTHOR_NATIVE_PASS_HANDOFF_PENDING',model='gpt-6.1-sol',model_reasoning_effort='max',
    toolchain=version,fresh_whole_sources=1,fresh_modules=own,source_sha256=sf['sources'][module]['sha256'],
    all_owned_count=len(decl),public_count=sum(not d['internal'] and not d['private'] for d in decl),private_count=sum(d['private'] for d in decl),
    generated_nonprivate_count=sum(d['internal'] and not d['private'] for d in decl),internal_includes_private=sum(d['internal'] for d in decl),
    native_setExporting_false=True,all_owned_private_generated_checked=True,own_axiom_unsafe_partial_implemented_by_rejected=True,
    axioms=sorted({a for d in decl for a in d['axioms']}),whole_source_zero_diagnostics=True,actual_loader_count=len(loaded),
    accepted_prerequisite_pairs=len(old),exact_root_accepted_prerequisites=True,real_headers_equal_actual_loader_set=True,
    no_author_or_development_new_target_fallback=True,unrelated_timecover_basepath_recenter_normalization_sources_not_imported=True,
    tracked_hash_count=len(before),hashes_unchanged=True,fresh_compiler_artifacts_unchanged_after_audit=True,
    old_prerequisites_rebuilt=False,old_declarations_reaudited=False,stdin_audit_readers_emit_no_object=True,
    prior_authorship_disclosure='This worker authored accepted old OpenSubsetIdentityExtension and RecenteredLocalAmbientExtension; neither is represented as a new nonauthor review.',
    independent_review_performed=False,root_acceptance_claimed=False,canonical_integration_performed=False,default_Lake_build_performed=False,
    original_poincare_complete=False,write_scope='resume-016 only',runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat()))
progress('fresh_all_owned_std3_pass_handoff_pending',development_only=False,all_owned=len(decl),loader_count=len(loaded),hash_locks=len(before))
print('AUTHOR NATIVE PASS',len(decl),len(loaded),len(before),flush=True)
