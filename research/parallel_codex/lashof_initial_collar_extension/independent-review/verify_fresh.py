"""Independent fresh2/all-owned gate. Run only after exact accepted prerequisite locks.
Only this directory is writable. Exact accepted prerequisites are reused.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json, os, re, subprocess, sys, time
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
ROOT=W.parents[3]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
rel=lambda p:str(Path(p).relative_to(ROOT))
lock=read(W/'INPUT_LOCK.json')
assert lock['status']=='EXACT_ROOT_ACCEPTED_PREREQUISITES_LOCKED'
freeze=read(W/'SOURCE_FREEZE.json')
sources={m:ROOT/d['source'] for m,d in freeze['sources'].items()}
MODS=list(sources)
assert MODS==['InitialTimeRescale','InitialCollarExtension']
for m,p in sources.items():assert sha(p)==freeze['sources'][m]['sha256']
for p,h in {**lock['control_files'],**lock['frozen_artifacts']}.items():
    assert sha(ROOT/p)==h,('frozen input drift',p)
EV=W/'evidence';EV.mkdir(exist_ok=False)
OBJ=EV/'objects';OBJ.mkdir(exist_ok=False)
assert not list(OBJ.iterdir())
save=lambda n,d:(EV/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
cfg=read(W/'environment.json')
paths=[OBJ,*map(Path,cfg['LEAN_PATH'].split(':'))]
assert len(set(paths))==len(paths) and all(p.is_dir()for p in paths)
assert all(not(p/(m+'.olean')).exists()for p in paths[1:]for m in MODS)
cfg['LEAN_PATH']=':'.join(map(str,paths))
save('environment.json',cfg)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None)
env['LEAN_PATH']=cfg['LEAN_PATH']
version=subprocess.run([cfg['tool'],'--version'],env=env,capture_output=True,text=True)
vl=version.stdout+version.stderr;(EV/'compiler-version.log').write_text(vl)
assert version.returncode==0 and vl.strip()=='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
spec=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
def imports(p):
    out=[];prelude=False
    for line in parser.without_comments(p.read_text()).splitlines():
        line=line.strip()
        if not line or line=='module':continue
        if line=='prelude':prelude=True;continue
        m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
        if not m:break
        out.extend(m[1].split())
    if not prelude and 'Init'not in out:out.insert(0,'Init')
    return out
approved=lock['approved_modules'];resolved={}
def resolve(m):
    if m in resolved:return
    p=sources[m]if m in sources else ROOT/approved[m]['source']
    assert p.is_file()
    resolved[m]=p.resolve()
    for d in imports(p):resolve(d)
for m in MODS:resolve(m)
for m,p in sources.items():
    assert resolved[m]==p.resolve()
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',parser.without_comments(p.read_text()))
save('real-headers.json',{m:dict(source=rel(p),imports=imports(p))for m,p in resolved.items()})
loader='''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
prior=EV/'PriorLoader.lean'
deps=list(dict.fromkeys(d for p in sources.values()for d in imports(p)if d not in MODS))
prior.write_text(''.join('import '+m+'\n'for m in deps)+loader)
audit=EV/'AllDeclarations.lean'
audit.write_text(''.join('import '+m+'\n'for m in MODS)+loader+'''
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[`InitialTimeRescale, `InitialCollarExtension]
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if targets.contains env.header.moduleNames[i.toNat]! then
        if ci.isAxiom then throwError "Own axiom {n}"
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\\t{env.header.moduleNames[i.toNat]!}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
''')
sig=EV/'Signatures.lean'
sig.write_text(''.join('import '+m+'\n'for m in MODS)+'''
#check @LashofInitialCollar.exists_initial_time_rescale
#check @LashofInitialCollar.exists_initial_collar_extension
''')
runs=[]
def run(stage,p,out=None):
    cmd=[cfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000']
    if out:cmd+=['--root='+str(p.parent),str(p),'-o',str(out)]
    else:cmd+=['--stdin']
    start=time.monotonic()
    q=subprocess.run(cmd,input=None if out else p.read_text(),cwd=cfg['cwd'],env=env,capture_output=True,text=True)
    log=q.stdout+q.stderr;(EV/(stage+'.log')).write_text(log)
    row=dict(stage=stage,command=cmd,exit_code=q.returncode,output_bytes=len(log.encode()),
             warning_count=len(re.findall(r'\bwarning:',log)),seconds=time.monotonic()-start)
    if out and q.returncode==0:row.update(output=rel(out),object_sha256=sha(out))
    if not out:row.update(input_sha256=sha(p),reader_emits_no_object=True)
    runs.append(row);save('runs.json',runs);print(stage,q.returncode,len(log.encode()),flush=True)
    assert q.returncode==0 and 'warning:'not in log and 'error:'not in log,log[-6000:]
    if out:assert not log
    return log
def loads(log):
    out={}
    for line in log.splitlines():
        q=line.split('\t')
        if q[0]!='LOAD':continue
        assert len(q)==3 and q[1]not in out
        p=Path(q[2]);out[q[1]]=dict(selected_path=str(p),resolved_path=str(p.resolve()),sha256=sha(p))
    return out
old=loads(run('prior-loader',prior))
assert set(old)==set(resolved)-set(MODS)
tracked={Path(__file__),W/'prepare_inputs.py',W/'SOURCE_FREEZE.json',W/'INPUT_LOCK.json',
         W/'REVIEW_INPUTS.json',W/'AUTHOR_INPUT_LOCK.json',W/'SEMANTIC_REVIEW.md',W/'environment.json',W/'accepted-overlay.json',
         EV/'environment.json',EV/'compiler-version.log',prior,audit,sig,Path(cfg['tool']),
         ROOT/'research/build435stable/verify-current.py'}|set(resolved.values())
for table in [lock['control_files'],lock['frozen_artifacts']]:tracked.update(ROOT/p for p in table)
matches={}
for m,d in old.items():
    a=approved[m];s=resolved[m];q=Path(d['resolved_path'])
    assert str(q)==a['object']and d['sha256']==a['object_sha256'],('accepted physical object mismatch',m)
    assert rel(s)==a['source']and sha(s)==a['source_sha256'],('accepted source mismatch',m)
    tracked.add(q)
    # Recheck all actual selected source/main-object pairs. Only research companions are
    # rehashed; old native companion digests remain bound by the accepted manifests.
    if '/research/'in str(q):
        for name,h in a['artifacts'].items():
            p=ROOT/name;assert sha(p)==h,('accepted research companion mismatch',m,name)
            tracked.add(p)
    matches[m]=dict(source=a['source'],source_sha256=a['source_sha256'],**d,
                    accepted_peer=a['accepted_peer'],accepted_artifacts=a['artifacts'],
                    reused_readonly_not_freshly_built=True)
save('accepted-prerequisite-match.json',matches);save('prior-loader.json',old)
overlay_before={n:str((ROOT/n).resolve())for n in read(W/'accepted-overlay.json')}
assert all((ROOT/n).is_file()for n in overlay_before)
save('overlay-before.json',overlay_before)
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry',
          *[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir()if p.is_dir()]]:
    for name in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
        if(d/name).is_file():tracked.add((d/name).resolve())
hashes=lambda:{rel(p):sha(p)for p in sorted(tracked)}
before=hashes();save('hashes-before.json',before)
for m,p in sources.items():run('compile-'+m,p,OBJ/(m+'.olean'))
fresh={rel(p):sha(p)for p in sorted(OBJ.rglob('*'))if p.is_file()and not p.is_symlink()}
save('fresh-object-artifacts.json',fresh)
log=run('all-declarations',audit);loaded=loads(log)
assert set(loaded)==set(resolved)and all(loaded[m]==d for m,d in old.items())
for m in MODS:
    p=str(OBJ/(m+'.olean'))
    assert loaded[m]['selected_path']==p and loaded[m]['resolved_path']==p
rows=[line.split('\t')[1:]for line in log.splitlines()if line.startswith('DECL\t')]
assert len(rows)==2 and len({r[1]for r in rows})==len(rows)and all(r[0]in MODS for r in rows)
assert {m:sum(r[0]==m for r in rows)for m in MODS}==dict(InitialTimeRescale=1,InitialCollarExtension=1)
save('actual-loader.json',loaded);save('all-compiled-declarations.json',rows)
run('signatures',sig)
for p,h in fresh.items():assert sha(ROOT/p)==h
after=hashes();save('hashes-after.json',after);assert before==after
overlay_after={n:str((ROOT/n).resolve())for n in overlay_before};assert overlay_before==overlay_after
save('overlay-after.json',overlay_after)
result=dict(status='INDEPENDENT_FRESH2_GATE_PASS',pass_=True,independent_verification=True,
     author_verification=False,reviewer_authored_targets=[],recorded_utc=datetime.now(timezone.utc).isoformat(),
     fresh_whole_sources=len(MODS),whole_source_zero_diagnostics=True,all_compiled_declarations=len(rows),
     module_counts={m:sum(r[0]==m for r in rows)for m in MODS},
     public_count=sum(r[2]=='false'and r[3]=='false'for r in rows),private_count=sum(r[3]=='true'for r in rows),
     generated_nonprivate_count=sum(r[2]=='true'and r[3]=='false'for r in rows),
     all_owned_private_generated_audited=True,own_axiom_unsafe_partial_implemented_by_rejected=True,
     allowed_axioms=['propext','Classical.choice','Quot.sound'],actual_loader_count=len(loaded),
     accepted_prerequisite_matches=len(old),accepted_research_object_count=sum('/research/'in d['resolved_path']for d in old.values()),
     recursive_headers_exact_actual_loader_match=True,initial_target_objects_empty=True,
     current_target_author_development_fallback_excluded=True,tracked_hash_count=len(before),hashes_unchanged=True,
     fresh_artifacts_unchanged=True,fresh_compiler_artifact_count=len(fresh),accepted_packs=lock['accepted_packs'],
     accepted_peer_frozen_artifacts_checked=len(lock['frozen_artifacts']),
     source_freeze_sha256=sha(W/'SOURCE_FREEZE.json'),toolchain=vl.strip(),runs=runs,
     old_prerequisite_mathematics_reaudited=False,prior_prerequisite_authorship_disclosed=True,
     reviewer_authored_prerequisites=['FiniteParameterPasting','CubeParameters','CubicalExtensionInput','TheoremCAdapter'],
     mathematical_author='proper_joint_review',all_native_companion_digests_rehashed=False,
     prior_authorship_examples_not_exhaustive=True,upstream_authorship_independence_claimed=False,
     selected_old_source_and_main_object_pairs_rehashed=True,research_companions_rehashed=True,
     prior_native_companions_bound_by_accepted_manifests=True,
     old_closure_rebuilt=False,default_Lake_build_performed=False,canonical_integration_performed=False,
     root_acceptance_performed=False,actual_one_parameter_producer_reviewed_as_reused_interface=True,
     actual_slice_B_constructed_by_accepted_cubical_extension=True,
     actual_compact_T_inside_D2_retained=True,actual_open_Nb_containing_closure_D2_retained=True,
     actual_positive_epsilon_constructed=True,whole_unitInterval_native_epsilon_t_rescale=True,
     same_J_original_h_scaled_time_agreement=True,pointwise_outside_T_relative_time_stationarity=True,
     whole_Nb_time_zero_original_h_agreement=True,
     exterior_identity_claimed=False,prescribed_U1_support_control_proved=False,
     initial_collar_gluing_proved=False,vertical_q_fixed_Nb_minus_T_assumed=False,squeezing_or_good_position_proved=False,LashofB_proved=False,S2_proved=False,original_poincare_complete=False)
result['pass']=result.pop('pass_');save('verification.json',result)
print('PASS',len(rows),len(loaded),len(before),flush=True)
