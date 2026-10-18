"""Read the already compiled worktree target; do not rebuild it or old proofs."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,subprocess
W=Path(__file__).resolve().parent;ROOT=W.parents[2]
M=ROOT/'coord/milestones/CX-001/20261018T031152Z'
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
cfg=read(W/'environment.json');v=read(M/'verification.json');assert v['status']=='AUTHOR_KERNEL_PASS_PENDING_PEER'
OBJ=Path(v['objects']);src=W/'NormalizedHandleExtension.lean'
assert src.resolve()==(ROOT/v['sources'][0]['path']).resolve()
assert sha(src)==v['sources'][0]['sha256']
E=W/'evidence';E.mkdir(exist_ok=False)
env=os.environ.copy()
for k in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
env['LEAN_PATH']=str(OBJ)+':'+cfg['LEAN_PATH']
probe=E/'LoaderAndSignature.lean'
probe.write_text('''import NormalizedHandleExtension
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 liftIO do
  for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
#check @LashofNormalizedHandleExtension.exists_normalized_sample_handle_extension
#print axioms LashofNormalizedHandleExtension.exists_normalized_sample_handle_extension
''')
cmd=[cfg['tool'],'--stdin']
r=subprocess.run(cmd,input=probe.read_text(),cwd=W,env=env,capture_output=True,text=True)
log=r.stdout+r.stderr;(E/'loader-signature.log').write_text(log)
assert r.returncode==0 and 'warning:'not in log and 'error:'not in log,log[-4000:]
loaded={}
for line in log.splitlines():
 if line.startswith('LOAD\t'):
  _,m,p=line.split('\t');assert m not in loaded
  loaded[m]=dict(selected_path=p,physical_object=str(Path(p).resolve()))
assert loaded['NormalizedHandleExtension']['selected_path']==str(OBJ/'NormalizedHandleExtension.olean')
legacy=Path(read(ROOT/'coord/LOCAL_ENVIRONMENT.json')['legacy_root'])
raw={
 'TwoStageHandleExtension':('lashof_two_stage_handle_extension/TwoStageHandleExtension.lean','frozen development only; no fresh/all-owned peer/root acceptance'),
 'SeamGoodPosition':('lashof_seam_good_position/SeamGoodPosition.lean','frozen development only; acceptance pending'),
 'SampleCollarRegions':('lashof_initial_collar_patch/SampleCollarRegions.lean','author fresh2/all44 checked; independent/root acceptance pending'),
 'InitialCollarPatch':('lashof_initial_collar_patch/InitialCollarPatch.lean','author fresh2/all44 checked; independent/root acceptance pending'),
 'ParameterBaseChange':('regular_family_time_pasting/ParameterBaseChange.lean','author fresh3/all48 checked; independent/root acceptance pending'),
 'ClosedCoverLocalHomeomorph':('regular_family_time_pasting/ClosedCoverLocalHomeomorph.lean','author fresh3/all48 checked; independent/root acceptance pending'),
 'RegularFamilyTimePasting':('regular_family_time_pasting/RegularFamilyTimePasting.lean','author fresh3/all48 checked; independent/root acceptance pending'),
 'CubeExtension':('lashof_cube_extension/CubeExtension.lean','ROOT_ACCEPTED actual cubical extension; readonly peer reuse'),
}
selected={}
for m,(name,status)in raw.items():
 a=ROOT/'research/parallel_codex'/name;b=legacy/'research/parallel_codex'/name
 assert a.is_file()and b.is_file()and sha(a)==sha(b)
 d=loaded[m];p=Path(d['physical_object']);assert p.is_file()
 selected[m]=dict(worktree_source=str(a),legacy_readonly_source=str(b),source_sha256=sha(a),
  **d,object_sha256=sha(p),acceptance_status=status)
rows=[]
for line in (M/'axioms.txt').read_text().splitlines():
 if line.startswith('DECL\t'):
  _,m,n,i,p,a=line.split('\t');axs=[s.strip()for s in a.strip('[]').split(',')if s.strip()]
  assert m=='NormalizedHandleExtension'and set(axs)<={'propext','Classical.choice','Quot.sound'}
  rows.append(dict(module=m,name=n,internal=i=='true',private=p=='true',axioms=axs))
assert len(rows)==v['all_owned_count']==10
fresh={str(p.relative_to(ROOT)):sha(p)for p in OBJ.rglob('*')if p.is_file()and not p.is_symlink()}
controls={str(p.relative_to(ROOT)):sha(p)for p in [M/'verification.json',M/'AllOwned.lean',M/'axioms.txt',M/'NormalizedHandleExtension.txt',ROOT/'tools/lean_check.py',ROOT/'coord/LOCAL_ENVIRONMENT.json',ROOT/'docs/LOCAL_BUILD.md',ROOT/'coord/tasks/CX-001.md']}
save=lambda n,d:(E/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
save('actual-loader.json',loaded);save('selected-prerequisites.json',selected);save('all-owned-declarations.json',rows)
save('fresh-object-artifacts.json',fresh);save('controls.json',controls)
result=dict(status='AUTHOR_TARGET_KERNEL_PASS_PENDING_CLAUDE_PEER_AND_PREREQUISITE_ACCEPTANCE',task='CX-001',
 recorded_utc=datetime.now(timezone.utc).isoformat(),worktree=str(ROOT),source=str(src),source_sha256=sha(src),
 actual_compiled_target_path=str(OBJ/'NormalizedHandleExtension.olean'),actual_compiled_target_sha256=sha(OBJ/'NormalizedHandleExtension.olean'),
 own_worktree_source_and_output=True,fresh_whole_target_sources=1,whole_target_zero_diagnostics=True,
 all_target_owned=10,public_count=sum(not x['private']and not x['internal']for x in rows),private_count=sum(x['private']for x in rows),
 all_owned_private_generated_audited=True,strict_standard_three_axioms=True,own_axiom_unsafe_partial_implemented_by_rejected=True,
 driver_milestone=str(M.relative_to(ROOT)),driver_verification_sha256=sha(M/'verification.json'),
 driver_record_source_commit_field_correction=dict(original_field='source_commit_at_start',actually_read_at_end=True,
  unmodified_original_value=v['source_commit_at_start'],task_entered_at='9f122e70',successful_driver_launched_at='93a156ca7eb5ed1a9c6c30ce9094aab80c2404e9',
  coordinator_fast_forward_during_run='c5a1bb0675628f638841f7b30edcccab30dc10f3',
  evidence_basis='Task launch / coordinator FF notifications and earlier retained driver verification; original milestone kept unmodified. This supplement does not claim the target is committed.'),
 actual_loader_modules=len(loaded),actual_loader_target_exact_fresh_object=True,selected_critical_prerequisite_pairs_hashed=len(selected),
 accepted_prerequisites_complete=False,independent_review_complete=False,peer='Claude (pending)',commit=None,
 source_frozen=True,old_mathematics_rebuilt=False,old_library_axiom_census_repeated=False,
 actual_same_original_h_whole_time_formula=True,epsilon_equal_one_separate=True,actual_whole_joining_face_and_total_regularity_consumed=True,
 full_B=False,full_S2=False,original_poincare_complete=False,
 metadata_reader_command=cmd,metadata_reader_exit_code=r.returncode,
 preserved_attempts=['development/attempt-001: whole compile passed with redundant sequencing warnings',
 'coord/milestones/CX-001/20261018T031023Z: compile failed after over-removal of final ring tactic; retained',
 'coord/milestones/CX-001/20261018T031058Z: target whole zero diagnostics, reader failed because partial Lean namespace lacked Lean.olean; retained',
 'coord/milestones/CX-001/20261018T031152Z: target whole zero diagnostics and all10 audit passed after own environment supplied full readonly native Lean namespace'])
save('verification.json',result)
print(json.dumps(dict(status=result['status'],all_owned=10,actual_loader=len(loaded),new_target_sha256=result['source_sha256']),indent=2))
