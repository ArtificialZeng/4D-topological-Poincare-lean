"""Independent whole-three-source gate, with only exact accepted prerequisites.

The semantic review is independent. Mechanical probing/hash plumbing follows
the previous frozen fresh4 review. No author/development target fallback.
"""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess, sys, time

sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
ROOT=W.parents[3]
EV=W/'evidence';EV.mkdir(exist_ok=False)
OBJ=EV/'objects';OBJ.mkdir(exist_ok=False)
OLD=EV/'accepted-objects';OLD.mkdir(exist_ok=False)
assert not list(OBJ.iterdir())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel=lambda p:str(Path(p).relative_to(ROOT))
full=lambda p:Path(p) if Path(p).is_absolute() else ROOT/p
def save(n,d):(EV/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
lock=json.loads((W/'INPUT_LOCK.json').read_text())
assert lock['status']=='ALL_REQUIRED_ACCEPTED_INPUTS_LOCKED'
for g in ['control_files','frozen_artifacts']:
    for p,h in lock[g].items():assert sha(full(p))==h,(g,p)
approved=lock['approved_modules'];bank=lock['accepted_artifact_hashes']
sf=json.loads((W/'SOURCE_FREEZE.json').read_text());mods=list(sf['sources'])
assert set(mods)=={'FiniteSourceChange','LocalAmbientExtension','OpenSubsetIdentityExtension'}
for m,d in sf['sources'].items():assert sha(ROOT/d['source'])==d['sha256'],m
native_cfg=ROOT/'research/parallel_codex/edwards_kirby_periodization/integration-relative-foundations/fresh-environment.json'
up=json.loads(native_cfg.read_text())
native_candidates=[Path(p) for p in up['LEAN_PATH'].split(':') if '/research/' not in p]
native_paths=[p for p in native_candidates if p.is_dir()]
paths=[OBJ,OLD,*native_paths]
source_roots=[]
for m,d in {**approved,**sf['sources']}.items():
    p=full(d['source']);q=p.parents[len(m.split('.'))-1]
    if str(q) not in source_roots:source_roots.append(str(q))
cfg=dict(tool=str(ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'),cwd=str(ROOT/'stable435/formal'),
    LEAN_PATH=':'.join(map(str,paths)),source_search_paths=source_roots,
    authoritative_source_map='SOURCE_FREEZE.json plus INPUT_LOCK.approved_modules; no ambiguous source search fallback',
    ignored_nonexistent_inherited_native_paths=[str(p) for p in native_candidates if not p.is_dir()],
    scope='Independent fresh3/all-owned; exact ROOT_ACCEPTED finite2/image5/source9 and their accepted prerequisite closure reused read-only.',
    all_current_target_author_and_development_prefixes_excluded=True)
save('environment.json',cfg)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=cfg['LEAN_PATH']
version=subprocess.run([cfg['tool'],'--version'],env=env,capture_output=True,text=True)
version_log=version.stdout+version.stderr;(EV/'compiler-version.log').write_text(version_log)
assert version.returncode==0 and version_log.strip()=='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
parserpath=ROOT/'research/build435stable/verify-current.py'
sp=importlib.util.spec_from_file_location('source_parser',parserpath);parser=importlib.util.module_from_spec(sp);sp.loader.exec_module(parser)
resolved={};headers={};order=[]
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
def resolve(m):
    if m in resolved:return
    if m in sf['sources']:d=sf['sources'][m]
    else:
        assert m in approved,('no accepted source/module',m)
        d=approved[m]
    p=full(d['source']).resolve();assert sha(p)==d.get('sha256',d.get('source_sha256')),('source hash',m)
    resolved[m]=p;headers[m]=imports(p)
    for n in headers[m]:resolve(n)
    order.append(m)
for m in mods:
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',parser.without_comments(full(sf['sources'][m]['source']).read_text()))
    assert all(not (p/(m+'.olean')).exists() for p in paths),('target fallback',m)
    resolve(m)
fresh_order=[m for m in order if m in mods]
save('build-order.json',fresh_order)
save('real-headers.json',{m:dict(source=rel(p),imports=headers[m]) for m,p in resolved.items()})
tracked=set(resolved.values())|{Path(cfg['tool']),Path(__file__).resolve(),W/'prepare_inputs.py',W/'SOURCE_FREEZE.json',
    W/'INPUT_LOCK.json',EV/'environment.json',EV/'compiler-version.log',native_cfg,parserpath}
for g in ['control_files','frozen_artifacts']:tracked.update(full(n).resolve() for n in lock[g])
expected={};overlay={}
for m in order:
    if m in mods:continue
    a=approved[m];q=full(a['object']).resolve()
    assert sha(q)==a['object_sha256'],('accepted object drift',m)
    f=Path(*m.split('.')).with_suffix('.olean')
    family={q,*q.parent.glob(q.name+'.*'),*q.parent.glob(q.stem+'.ir*'),*q.parent.glob(q.stem+'.ilean')}
    family={p.resolve() for p in family if p.is_file()}
    for p in family:
        assert str(p) in bank and sha(p)==bank[str(p)],('unaccepted old companion',m,p)
    tracked.update(family)
    if '/research/' in str(q) or m.startswith('DifferentialGeometry.'):
        for p in sorted(family):
            dest=OLD/f.parent/p.name;dest.parent.mkdir(parents=True,exist_ok=True)
            assert not dest.exists();dest.symlink_to(p)
            overlay[str(dest.relative_to(W))]=dict(target=str(p),sha256=sha(p))
    expected[m]=dict(source=rel(resolved[m]),source_sha256=a['source_sha256'],accepted_object=str(q),
        accepted_object_sha256=a['object_sha256'],provenance=a['provenance'],artifacts={rel(p):sha(p) for p in sorted(family)})
save('accepted-prerequisite-match.json',expected);save('accepted-object-overlay.json',overlay)
for m in mods:assert all(not (p/(m+'.olean')).exists() for p in paths),('target fallback after overlay',m)
runs=[]
def run(stage,p,output=None):
    cmd=[cfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000']
    if output:cmd+=['--root='+str(p.parent),str(p),'-o',str(output)];data=None
    else:cmd+=['--stdin'];data=p.read_text()
    t=time.monotonic();q=subprocess.run(cmd,input=data,cwd=cfg['cwd'],env=env,capture_output=True,text=True)
    log=q.stdout+q.stderr;(EV/(stage+'.log')).write_text(log)
    row=dict(stage=stage,command=cmd,exit_code=q.returncode,output_bytes=len(log.encode()),
        warning_count=len(re.findall(r'\bwarning:',log)),seconds=time.monotonic()-t)
    if output and q.returncode==0:row.update(output=rel(output),object_sha256=sha(output))
    if not output:row.update(input_sha256=sha(p),audit_reader_emits_no_object=True)
    runs.append(row);save('runs.json',runs);print(stage,q.returncode,len(log.encode()),flush=True)
    assert q.returncode==0 and 'warning:' not in log and 'error:' not in log,log
    if output:assert not log,log
    return log
loader='''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
def loads(log):
    out={}
    for line in log.splitlines():
        v=line.split('\t')
        if v[0]!='LOAD':continue
        assert len(v)==3 and v[1] not in out
        out[v[1]]=dict(selected_path=v[2],resolved_path=str(Path(v[2]).resolve()),sha256=sha(v[2]))
    return out
prior=EV/'PriorLoader.lean'
prior_names=sorted({n for m in mods for n in headers[m] if n not in mods})
prior.write_text(''.join('import '+n+'\n' for n in prior_names)+loader)
audit=EV/'AllDeclarations.lean'
audit.write_text(''.join('import '+m+'\n' for m in mods)+loader+'''
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`FiniteSourceChange, `LocalAmbientExtension, `OpenSubsetIdentityExtension]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if owned.contains env.header.moduleNames[i.toNat]! then
        if ci.isAxiom then throwError "Own axiom {n}"
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\\t{env.header.moduleNames[i.toNat]!}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
''')
sig=EV/'Signatures.lean'
sig.write_text(''.join('import '+m+'\n' for m in mods)+''.join('#check @'+n+'\n' for n in [
    'EdwardsKirbyLocalAmbientExtension.exists_finite_source_change',
    'OpenSubsetHomeomorph.exists_identityExtension',
    'EdwardsKirbyLocalAmbientExtension.exists_local_ambient_extension']))
tracked.update([prior,audit,sig])
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry',
        *[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir()]]:
    for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
        if (d/n).is_file():tracked.add((d/n).resolve())
hashes=lambda:{rel(p):sha(p) for p in sorted(tracked)}
before=hashes();save('hashes-before.json',before)
old=loads(run('prior-loader',prior));assert set(old)==set(resolved)-set(mods)
for m,d in old.items():
    assert d['sha256']==expected[m]['accepted_object_sha256']
    assert Path(d['resolved_path'])==Path(expected[m]['accepted_object'])
save('prior-loader.json',old)
fresh_artifacts={}
for m in fresh_order:
    q=OBJ/(m+'.olean');assert not q.exists()
    run('compile-'+m,resolved[m],q)
    family={q,*q.parent.glob(q.name+'.*'),*q.parent.glob(q.stem+'.ir*'),*q.parent.glob(q.stem+'.ilean')}
    fresh_artifacts[m]={str(p.relative_to(W)):sha(p) for p in sorted(family) if p.is_file()}
log=run('all-declarations',audit);loaded=loads(log)
assert set(loaded)==set(resolved) and all(loaded[m]==d for m,d in old.items())
for m in mods:
    q=OBJ/(m+'.olean');assert not q.is_symlink() and Path(loaded[m]['selected_path'])==q and Path(loaded[m]['resolved_path'])==q
rows=[l.split('\t')[1:] for l in log.splitlines() if l.startswith('DECL\t')]
assert rows and set(r[0] for r in rows)==set(mods) and len({r[1] for r in rows})==len(rows)
assert sum(r[0]=='OpenSubsetIdentityExtension' for r in rows)==20
save('all-compiled-declarations.json',rows);save('actual-loader.json',loaded);save('fresh-object-artifacts.json',fresh_artifacts)
run('signatures',sig)
for n,d in overlay.items():
    q=W/n;assert q.is_symlink() and str(q.resolve())==d['target'] and sha(q)==d['sha256']
for m,files in fresh_artifacts.items():
    for n,h in files.items():assert sha(W/n)==h
after=hashes();save('hashes-after.json',after);assert before==after
pub=sum(r[2]=='false' and r[3]=='false' for r in rows)
private=sum(r[3]=='true' for r in rows)
generated=sum(r[2]=='true' and r[3]=='false' for r in rows)
assert pub+private+generated==len(rows)
v=dict(status='INDEPENDENT_FRESH3_GATE_PASS',independent_verification=True,author_verification=False,reviewer_authored_targets=[],
    recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),fresh_whole_sources=3,whole_source_zero_diagnostics=True,
    all_compiled_declarations=len(rows),module_counts={m:sum(r[0]==m for r in rows) for m in mods},
    public_count=pub,private_count=private,generated_nonprivate_count=generated,
    internal_count_includes_private=sum(r[2]=='true' for r in rows),
    all_owned_private_generated_audited=True,own_axiom_unsafe_partial_implemented_by_rejected=True,
    allowed_axioms=['propext','Classical.choice','Quot.sound'],actual_loader_count=len(loaded),
    recursive_headers_exact_actual_loader_set_match=True,accepted_prerequisite_source_object_family_matches=len(old),
    accepted_research_object_count=sum('/research/' in d['resolved_path'] for d in old.values()),
    accepted_file_symlink_count=len(overlay),initial_target_objects_empty=True,
    author_and_development_current_target_fallback_excluded=True,
    tracked_hash_count=len(before),hashes_unchanged=True,frozen_upstream_regular_artifacts_checked=len(lock['frozen_artifacts']),
    source_freeze_sha256=sha(W/'SOURCE_FREEZE.json'),toolchain=version_log.strip(),runs=runs,
    root_author_two_source_all_owned_gate_claimed=False,old_prerequisite_mathematics_reaudited=False,
    prior_prerequisite_authorship_disclosed=True,root_acceptance_performed=False,
    old_native_closure_rebuilt=False,default_Lake_build_performed=False,canonical_integration_performed=False,
    general_parameter_isotopy_extension_proved=False,LashofC_proved=False,LashofB_proved=False,S2_proved=False,
    original_poincare_formalization_complete=False)
v['pass']=True;save('verification.json',v)
print('PASS',len(rows),len(loaded),len(before),flush=True)
