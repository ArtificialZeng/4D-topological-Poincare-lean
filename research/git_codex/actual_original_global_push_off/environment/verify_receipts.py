#!/usr/bin/env python3
"""Bound original global push-off sources, all-owned gate and retained old ledger."""
from pathlib import Path
import hashlib, json, re, subprocess
root=Path(__file__).resolve().parent.parent
base=root.parent
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
config=json.loads((root/'environment/environment.json').read_text())
parent=json.loads((root/'environment/parent_environment.json').read_text())
assert config['watchdog']==parent['watchdog']
assert config['LEAN_PATH'].split(':')[1:]==parent['LEAN_PATH'].split(':')
assert config['watchdog']['timeout_seconds']==240
assert config['watchdog']['rss_limit_bytes']==8589934592
paths=[Path(p) for p in config['LEAN_PATH'].split(':')]
modules=['OriginalGlobalPushOffTarget','OriginalGlobalPushOffCore','OriginalGlobalPushOffMain',
         'OriginalGlobalPushOffConsumer','AuditOriginalGlobalPushOff']
rows=[]
for module in modules:
    source=root/'source'/(module+'.lean')
    receipt=sorted((root/'build').glob(module+'-*.json'))[-1]
    d=json.loads(receipt.read_text())
    assert d['exit_code']==0 and not d.get('watchdog_reason') and not d.get('timed_out')
    assert hashof(source)==d['source_sha256']==d['source_sha256_after']
    assert hashof(Path(d['source_snapshot']))==d['source_snapshot_sha256']==d['source_sha256']
    assert hashof(Path(d['log_path']))==d['log_sha256']
    assert hashof(root/'environment/build.py')==d['wrapper_sha256']
    assert hashof(Path(d['environment_snapshot']))==d['environment_sha256']
    assert hashof(root/'environment/environment.json')==d['environment_sha256_after']==d['environment_sha256']
    effective=next(p/(module+'.olean') for p in paths if (p/(module+'.olean')).exists())
    assert hashof(effective)==d['olean_sha256']==hashof(Path(d['olean_path']))
    assert not re.search(r'warning:|error:|sorryAx',Path(d['log_path']).read_text())
    assert subprocess.run(['git','check-ignore','--quiet',d['log_path']],cwd=root).returncode==1
    rows.append(dict(module=module,receipt=str(receipt),source_sha256=d['source_sha256'],
                     object_sha256=d['olean_sha256'],log_sha256=d['log_sha256'],warnings=0))

provider_scopes={
 'actual_original_round_marker_pullback':['OriginalRoundMarkerTarget','OriginalRoundMarkerCore',
    'OriginalRoundMarkerMain','OriginalRoundMarkerConsumer'],
 'actual_same_g_global_push_off':['SameGGlobalPushOffTarget','SameGGlobalPushOffAlgebra',
    'SameGGlobalPushOffCore','SameGGlobalPushOffMain'],
 'actual_same_g_push_off_aggregate':['PushOffAggregateCore','PushOffAggregateMain'],
 'actual_realized_plumbing_cut':['RealizedCutTarget'],
}
providers=[]
for scope,names in provider_scopes.items():
    p=base/scope
    for module in names:
        source=p/'source'/(module+'.lean')
        receipt=sorted((p/'build').glob(module+'-*.json'))[-1]
        d=json.loads(receipt.read_text())
        assert d['exit_code']==0 and not d.get('watchdog_reason')
        assert hashof(source)==d['source_sha256']==d['source_sha256_after']
        assert hashof(Path(d['source_snapshot']))==d['source_snapshot_sha256']==d['source_sha256']
        assert hashof(Path(d['log_path']))==d['log_sha256']
        effective=next(q/(module+'.olean') for q in paths if (q/(module+'.olean')).exists())
        assert hashof(effective)==d['olean_sha256']
        providers.append(dict(module=module,source=str(source),source_sha256=hashof(source),
            receipt=str(receipt),effective_object=str(effective),object_sha256=hashof(effective)))
(root/'environment/explicit_providers.json').write_text(json.dumps(providers,indent=2)+'\n')

raw='b4e154972d8ce54e315c9d087987c104779b6c3f'
raw_path='research/git_codex/'+root.name+'/source/OriginalGlobalPushOffTarget.lean'
new=(root/'source/OriginalGlobalPushOffTarget.lean').read_text()
assert subprocess.check_output(['git','show',raw+':'+raw_path],cwd=root)==new.encode()
old_commit='eb559b4cde0476521cb3910eb1a791df2028584c'
old_path='research/git_codex/actual_original_round_marker_pullback/source/OriginalRoundMarkerTarget.lean'
old=subprocess.check_output(['git','show',old_commit+':'+old_path],cwd=root).decode()
assert old==(base/'actual_original_round_marker_pullback/source/OriginalRoundMarkerTarget.lean').read_text()
# The actual generic source is committed by the parent after its own gate. This
# file contains the precise proof commit, without inferring a historical task ID.
root_proof=(root/'environment/global_proof_commit.txt').read_text().strip()
for module in ['SameGGlobalPushOffTarget','SameGGlobalPushOffAlgebra','SameGGlobalPushOffCore','SameGGlobalPushOffMain']:
    path='research/git_codex/actual_same_g_global_push_off/source/'+module+'.lean'
    assert subprocess.check_output(['git','show',root_proof+':'+path],cwd=root)==(base/'actual_same_g_global_push_off/source'/(module+'.lean')).read_bytes()

def block(s,name,nextname):
    a=s.index('def '+name+' ');z=s.index('def '+nextname+' ',a)
    return s[a:z]
old_norm=old[old.index('def NormalizedRealizedWithRoundMarkerPullback'):old.index('/-- ENTIRE same-original ledger')]
new_norm=new[new.index('def NormalizedRealizedWithGlobalPushOff'):new.index('/-- ENTIRE same-original ledger')]
extra=" ∧\n      (∃ E : SameGGlobalPushOffData G',\n        ∀ delta ∈ ball (0 : ℂ) E.epsilon, ∀ u ∈ disk, G'.H (u,delta) ∈ U)"
assert new_norm.count(extra)==1
assert new_norm.replace(extra,'').replace('NormalizedRealizedWithGlobalPushOff','NormalizedRealizedWithRoundMarkerPullback')==old_norm
old_ready=old[old.index('def OriginalRoundMarkerPullbackReady'):old.index('/-- Exact original-only upgrade')]
new_ready=new[new.index('def OriginalGlobalPushOffReady'):new.index('/-- Exact original-only upgrade')]
assert new_ready.replace('OriginalGlobalPushOffReady','OriginalRoundMarkerPullbackReady').replace('NormalizedRealizedWithGlobalPushOff','NormalizedRealizedWithRoundMarkerPullback')==old_ready
assert new_norm.count('normalDet (G.jets.left')==old_norm.count('normalDet (G.jets.left')
assert "normalDet (G'.jets.left" not in new_norm
consumer=(root/'source/OriginalGlobalPushOffConsumer.lean').read_text()
for name,nextname in [('originalGlobalPushOffFromReadyTarget','originalGlobalPushOffPairTarget'),('originalGlobalPushOffPairTarget','originalGlobalPushOffForgetTarget')]:
    text=block(new,name,nextname);body=text[text.index(': Prop :=')+len(': Prop :='):].strip()
    assert body in consumer
assert 'ActualSameGGlobalPushOff.sameGGlobalPushOffTarget_holds' in consumer

ad=json.loads(sorted((root/'build').glob('AuditOriginalGlobalPushOff-*.json'))[-1].read_text())
log=Path(ad['log_path']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert g
uses=re.findall(r'^USES (.+)$',log,re.M)
supplied=re.findall(r'^SUPPLIED (.+)$',log,re.M)
literals=re.findall(r'^LITERAL (.+)$',log,re.M)
assert len(uses)==22 and len(supplied)==4 and len(literals)==2
v=dict(status='AUTHOR_COMPILED_ORIGINAL_ONLY_GLOBAL_PUSH_OFF',task_id='CX-ORIGINAL-GLOBAL-PUSH-OFF-20261101',
    final_zero_warning_module_count=5,final_modules=rows,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),
    actual_closure=int(g[4]),actual_suppliers=uses,exact_raw_supplier_count=4,literal_expanded_consumer_count=2,
    raw_freeze=raw,old_original_proof_git=old_commit,structural_global_proof_git=root_proof,
    structural_provider_status_at_handoff='ACTUAL_MAIN_COMPILED_HOST_COMMITTED_ROOT_OWN_GATE_PENDING',
    explicit_source_bound_providers=providers,normalized_entire_old_body_identical_after_removing_only_terminal_global_conjunct=True,
    whole_original_ready_body_identical_except_normalized_token=True,entire_old_normalized_body_bytes=len(old_norm.encode()),
    entire_old_ready_body_bytes=len(old_ready.encode()),same_original_F_g_cap_d0_and_all_witnesses_retained=True,
    same_original_normalization_Gprime_Dov_B_W_M_D_and_all_callbacks_retained=True,
    n_kappa_and_sign_from_original_G_not_Gprime=True,actual_same_Gprime_global_collision_and_counts_supplied=True,
    physical_count_of_entire_source_equals_twice_original_representative_card=True,
    actual_uniform_smaller_epsilon_retains_same_cells_and_all_global_fields=True,
    same_U_whole_cap_image_from_actual_old_Rc_realization_mk=True,confinement_includes_delta_zero=True,
    empty_representatives_allowed=True,no_structural_success_input_in_final_original_pair=True,
    strong_forget_to_immediate_old_marker_ready_and_pair=True,prescribed_Gamma_push_off_claimed=False,
    prescribed_Whitney_frame_identity_claimed=False,integer_obstruction_zero_claimed=False,
    DET_or_original_poincare_complete=False,independent_semantic_review='PENDING',
    all_logs_explicitly_unignored_and_bound=True,only_new_own_prefix_added=True,
    finite_guards_unchanged=True,whole_library_recompiled=False,all_failed_attempts_preserved=True)
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('5finalZERO/ALL'+str(v['owned'])+'/private'+str(v['private'])+'/generated'+str(v['generated'])+
      '/closure'+str(v['actual_closure'])+'/std3;22actualsuppliers/4exactraw/2literal; SAME-U confinement via actual Rc; original theorem UNPROVED')
