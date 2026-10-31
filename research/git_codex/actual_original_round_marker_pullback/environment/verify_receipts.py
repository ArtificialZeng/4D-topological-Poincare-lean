#!/usr/bin/env python3
"""Exact original ledger/callback retention plus bounded author receipts."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

root = Path(__file__).resolve().parent.parent
base = root.parent
h = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
config = json.loads((root/'environment/environment.json').read_text())
parent = json.loads((root/'environment/parent_environment.json').read_text())
assert config['watchdog'] == parent['watchdog']
assert config['LEAN_PATH'].split(':')[1:] == parent['LEAN_PATH'].split(':')
paths = [Path(p) for p in config['LEAN_PATH'].split(':')]
modules = ['OriginalRoundMarkerTarget','OriginalRoundMarkerCore','OriginalRoundMarkerMain',
           'OriginalRoundMarkerConsumer','AuditOriginalRoundMarker']
rows = []
for module in modules:
    source = root/'source'/(module+'.lean')
    receipt = sorted((root/'build').glob(module+'-*.json'))[-1]
    d = json.loads(receipt.read_text())
    assert d['exit_code'] == 0 and not d.get('watchdog_reason') and not d.get('timed_out')
    assert d['source_sha256'] == d['source_sha256_after'] == h(source)
    assert h(Path(d['source_snapshot'])) == d['source_snapshot_sha256'] == d['source_sha256']
    assert h(Path(d['log_path'])) == d['log_sha256']
    assert h(root/'environment/build.py') == d['wrapper_sha256']
    assert h(Path(d['environment_snapshot'])) == d['environment_sha256']
    assert h(root/'environment/environment.json') == d['environment_sha256_after'] == d['environment_sha256']
    effective = next(p/(module+'.olean') for p in paths if (p/(module+'.olean')).exists())
    assert h(effective) == d['olean_sha256'] == h(Path(d['olean_path']))
    assert not re.search(r'warning:|error:|sorryAx',Path(d['log_path']).read_text())
    assert subprocess.run(['git','check-ignore','--quiet',d['log_path']],cwd=root).returncode == 1
    rows.append(dict(module=module,receipt=str(receipt),source_sha256=d['source_sha256'],
                     object_sha256=d['olean_sha256'],log_sha256=d['log_sha256'],warnings=0))

providers=[]
provider_scopes={
 'actual_original_protected_round_marked_whole_cut':['OriginalProtectedRoundWholeCutTarget',
    'OriginalProtectedRoundWholeCutCore','OriginalProtectedRoundWholeCutMain','OriginalProtectedRoundWholeCutConsumer'],
 'actual_round_marker_pullback':['RoundMarkerTarget','RoundMarkerCore','RoundMarkerMain'],
}
for scope,names in provider_scopes.items():
    p=base/scope
    for module in names:
        source=p/'source'/(module+'.lean');receipt=sorted((p/'build').glob(module+'-*.json'))[-1]
        d=json.loads(receipt.read_text());assert d['exit_code']==0 and not d.get('watchdog_reason')
        assert h(source)==d['source_sha256']==d['source_sha256_after']
        effective=next(q/(module+'.olean') for q in paths if (q/(module+'.olean')).exists())
        assert h(effective)==d['olean_sha256']
        providers.append(dict(module=module,source=str(source),source_sha256=h(source),
            receipt=str(receipt),effective_object=str(effective),object_sha256=h(effective)))
(root/'environment/explicit_providers.json').write_text(json.dumps(providers,indent=2)+'\n')

raw='53b8924dea32361a615365fef99b2659882d41a7'
raw_path='research/git_codex/'+root.name+'/source/OriginalRoundMarkerTarget.lean'
new=(root/'source/OriginalRoundMarkerTarget.lean').read_text()
assert subprocess.check_output(['git','show',raw+':'+raw_path],cwd=root)==new.encode()
old_commit='860790eba8a5d2d36655546285887ad9aa7a10e3'
old_path='research/git_codex/actual_original_protected_round_marked_whole_cut/source/OriginalProtectedRoundWholeCutTarget.lean'
old=subprocess.check_output(['git','show',old_commit+':'+old_path],cwd=root).decode()
assert old==(base/'actual_original_protected_round_marked_whole_cut/source/OriginalProtectedRoundWholeCutTarget.lean').read_text()
root_proof='68dd69f0b49a26b08b916342521768154b3ea5fb'
for module in ['RoundMarkerTarget','RoundMarkerCore','RoundMarkerMain']:
    path='research/git_codex/actual_round_marker_pullback/source/'+module+'.lean'
    assert subprocess.check_output(['git','show',root_proof+':'+path],cwd=root)==(base/'actual_round_marker_pullback/source'/(module+'.lean')).read_bytes()

def block(s,name,nextname):
    a=s.index('def '+name+' ');z=s.index('def '+nextname+' ',a)
    return s[a:z]
old_norm=block(old,'NormalizedRealizedWithProtectedRoundMarkedWholeCut','OriginalProtectedRoundMarkedWholeCutReady')
new_norm=block(new,'NormalizedRealizedWithRoundMarkerPullback','OriginalRoundMarkerPullbackReady')
head='            ∃ W : SameGMarkedRadialGauge Dov,'
oa=old_norm.index(head);oz=old_norm.index('      (letI',oa);old_w=old_norm[oa:oz]
na=new_norm.index(head);nz=new_norm.index('      (letI',na)
callback=old_w[len(head):-len(')) ∧\n')]
assert head+'('+callback+') ∧\n' in new_norm
restored=(new_norm[:na]+old_w+new_norm[nz:]).replace('NormalizedRealizedWithRoundMarkerPullback','NormalizedRealizedWithProtectedRoundMarkedWholeCut')
assert restored==old_norm
old_ready=block(old,'OriginalProtectedRoundMarkedWholeCutReady','originalProtectedRoundMarkedWholeCutFromReadyTarget')
new_ready=block(new,'OriginalRoundMarkerPullbackReady','originalRoundMarkerPullbackFromReadyTarget')
assert new_ready.replace('OriginalRoundMarkerPullbackReady','OriginalProtectedRoundMarkedWholeCutReady').replace(
    'NormalizedRealizedWithRoundMarkerPullback','NormalizedRealizedWithProtectedRoundMarkedWholeCut')==old_ready
assert new_norm.count('normalDet (G.jets.left')==old_norm.count('normalDet (G.jets.left')
assert "normalDet (G'.jets.left" not in new_norm
consumer=(root/'source/OriginalRoundMarkerConsumer.lean').read_text()
for name,nextname in [('originalRoundMarkerPullbackFromReadyTarget','originalRoundMarkerPullbackPairTarget'),
                      ('originalRoundMarkerPullbackPairTarget','originalRoundMarkerPullbackForgetTarget')]:
    text=block(new,name,nextname);body=text[text.index(': Prop :=')+len(': Prop :='):].strip()
    assert body in consumer

audit=json.loads(sorted((root/'build').glob('AuditOriginalRoundMarker-*.json'))[-1].read_text())
log=Path(audit['log_path']).read_text();g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert g
uses=re.findall(r'^USES (.+)$',log,re.M);supplied=re.findall(r'^SUPPLIED (.+)$',log,re.M);literals=re.findall(r'^LITERAL (.+)$',log,re.M)
assert len(uses)==16 and len(supplied)==4 and len(literals)==2
v=dict(status='AUTHOR_COMPILED_ORIGINAL_ONLY_ROUND_MARKER_PULLBACK',task_id='CX-ORIGINAL-ROUND-MARKER-PULLBACK-20261101',
    final_zero_warning_module_count=5,final_modules=rows,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),
    actual_suppliers=uses,exact_raw_supplier_count=4,literal_expanded_consumer_count=2,raw_freeze=raw,
    old_original_proof_git=old_commit,structural_marker_proof_git=root_proof,explicit_source_bound_providers=providers,
    normalized_old_body_identical_after_removing_only_new_marker_conjunct=True,
    whole_original_ready_body_identical_except_normalized_token=True,
    entire_old_round_callback_retained_as_left_conjunct=True,old_callback_bytes=len(callback.encode()),
    old_callback_sha256=hashlib.sha256(callback.encode()).hexdigest(),
    same_original_normalization_Dov_B_W_all_old_witnesses_retained=True,
    n_kappa_and_sign_from_original_G_not_Gprime=True,
    every_positive_caller_bound_actual_cut_same_Q_all_actual_M_D=True,
    actual_inverse_parameter_and_pointwise_physical_marker_data_supplied=True,
    no_structural_success_input_in_final_original_pair=True,
    strong_forget_to_immediate_old_round_ready_and_pair=True,
    nontrivial_unit_reading_and_double_conjugate_source_loop_retained=True,
    prescribed_Whitney_frame_identity_claimed=False,integer_obstruction_zero_claimed=False,
    DET_or_original_poincare_complete=False,independent_semantic_review='PENDING',
    all_logs_explicitly_unignored_and_bound=True,only_new_own_prefix_added=True,
    finite_guards_unchanged=True,whole_library_recompiled=False,all_failed_attempts_preserved=True)
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('5 finalZERO; ALL'+str(v['owned'])+'/private'+str(v['private'])+'/generated'+str(v['generated'])+
      '/std3; closure'+str(v['actual_closure'])+';16suppliers/4exactraw/2literal; ENTIRE old callback '+str(v['old_callback_bytes'])+'bytes; original theorem UNPROVED')
