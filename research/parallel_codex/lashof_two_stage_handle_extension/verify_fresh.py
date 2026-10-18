"""Author fresh1/all-owned gate for actual original-data two-stage regular handle extension.
Only this directory is writable. Exact accepted prerequisites are reused.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, importlib.util, json, os, re, subprocess, sys, time
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
ROOT=W.parents[2]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
rel=lambda p:str(Path(p).relative_to(ROOT))
lock=read(W/'INPUT_LOCK.json')
author=dict(files={},author_packs=[])
freeze=read(W/'SOURCE_FREEZE.json')
sources={m:ROOT/d['source'] for m,d in freeze['sources'].items()}
MODS=list(sources)
assert MODS==['TwoStageHandleExtension']
for m,p in sources.items():assert sha(p)==freeze['sources'][m]['sha256']
for p,h in {**lock['control_files'],**lock['frozen_artifacts'],**author['files']}.items():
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
  let targets : Array Name := #[`TwoStageHandleExtension]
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
#check @LashofTwoStageHandle.remainingTime
#check @LashofTwoStageHandle.remainingTime_zero
#check @LashofTwoStageHandle.remainingTime_one
#check @LashofTwoStageHandle.remainingTime_coe
#check @LashofTwoStageHandle.exists_two_stage_handle_extension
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
tracked={Path(__file__),W/'SOURCE_FREEZE.json',W/'INPUT_LOCK.json',W/'PROVENANCE.json',
         W/'PROOF_NOTES.md',W/'TARGET_AND_PRODUCERS.md',W/'environment.json',W/'source.md',W/'problem.md',W/'prepare_inputs.py',W/'GATE_REUSE.json',W/'accepted-overlay.json',EV/'environment.json',EV/'compiler-version.log',
         prior,audit,sig,Path(cfg['tool']),ROOT/'research/build435stable/verify-current.py'}|set(resolved.values())
for table in [lock['control_files'],lock['frozen_artifacts'],author['files']]:tracked.update(ROOT/p for p in table)
matches={}
for m,d in old.items():
    a=approved[m];s=resolved[m];q=Path(d['resolved_path'])
    assert str(q)==a['object']and d['sha256']==a['object_sha256'],('accepted physical object mismatch',m)
    assert rel(s)==a['source']and sha(s)==a['source_sha256'],('accepted source mismatch',m)
    family={q,*q.parent.glob(q.name+'.*'),*q.parent.glob(q.stem+'.ir*'),*q.parent.glob(q.stem+'.ilean')}
    family={p.resolve()for p in family if p.is_file()}
    assert {rel(p)for p in family}==set(a['artifacts']),('accepted family membership drift',m)
    for p in family:assert sha(p)==a['artifacts'][rel(p)],('accepted companion mismatch',m,str(p))
    tracked.update(family)
    matches[m]=dict(source=a['source'],source_sha256=a['source_sha256'],**d,artifacts=a['artifacts'],
                    accepted_peer_matches=a['accepted_peer_matches'],reused_readonly_not_freshly_built=True)
save('accepted-prerequisite-match.json',matches);save('prior-loader.json',old)
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry',
          *[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir()if p.is_dir()]]:
    for name in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
        if(d/name).is_file():tracked.add((d/name).resolve())
hashes=lambda:{rel(p):sha(p)for p in sorted(tracked)}
links=read(W/'accepted-overlay.json')
def overlay_state():
    result={}
    for n,d in links.items():
        p=ROOT/n
        assert p.is_symlink() and str(p.resolve())==d['physical_path'],('accepted link drift',n)
        result[n]=d['physical_path']
    return result
ob=overlay_state();save('overlay-before.json',ob)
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
assert rows and len({r[1]for r in rows})==len(rows)and all(r[0]in MODS for r in rows)
save('actual-loader.json',loaded);save('all-compiled-declarations.json',rows)
run('signatures',sig)
for p,h in fresh.items():assert sha(ROOT/p)==h
after=hashes();save('hashes-after.json',after);assert before==after
oa=overlay_state();save('overlay-after.json',oa);assert ob==oa
result=dict(status='AUTHOR_FRESH1_GATE_PASS',pass_=True,independent_verification=False,
     author_verification=True,author_targets=MODS,recorded_utc=datetime.now(timezone.utc).isoformat(),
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
     accepted_peer_frozen_artifacts_checked=len(lock['frozen_artifacts']),author_packs=author['author_packs'],
     author_frozen_artifacts_checked=sum(p['artifacts_checked']for p in author['author_packs']),
     source_freeze_sha256=sha(W/'SOURCE_FREEZE.json'),toolchain=vl.strip(),runs=runs,
     old_prerequisite_mathematics_reaudited=False,prior_prerequisite_authorship_disclosed=True,
     prior_authored_prerequisites=['SampleCollarRegions','InitialCollarPatch','InitialTimeRescale','InitialCollarExtension','UniformLocalTimeRelativeSupport'],
     native_companions_rehashed_against_accepted_manifests=True,
     old_closure_rebuilt=False,default_Lake_build_performed=False,canonical_integration_performed=False,
     root_acceptance_performed=False,actual_full_time_ambient_R_and_compact_D_produced_by_C=True,
     actual_initial_patch_produced_with_same_D_obstacle=True,
     actual_atTime_regular_first_endpoint_produced=True,
     actual_remaining_time_native_I_map_and_endpoints_proved=True,
     actual_eta_pullback_preserves_same_D_support_and_joint_inverse=True,
     actual_seam_consumer_produces_second_regular_G=True,
     actual_F_G_whole_front_matching_proved=True,
     same_original_attaching_common_N_both_original_h_formulas_proved=True,
     desired_K_J_H_F_G_or_avoidance_is_a_premise=False,
     special_W_and_whole_intersection_factorization_are_explicit_inputs=True,
     spatial_cover_reproved_here=False,time_concatenation_proved_here=False,
     arbitrary_original_AgreeNear_reduction_proved=False,
     prescribed_U1_support_proved=False,full_good_position_or_B_proved=False,
     S2_proved=False,original_poincare_complete=False)
result['pass']=result.pop('pass_');save('verification.json',result)
print('PASS',len(rows),len(loaded),len(before),flush=True)
