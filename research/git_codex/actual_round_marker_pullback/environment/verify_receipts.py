from pathlib import Path
import datetime, hashlib, json, re, subprocess
root=Path(__file__).resolve().parent.parent
def h(p):return hashlib.sha256(p.read_bytes()).hexdigest()
cfg=json.loads((root/'environment/environment.json').read_text())
base=Path(cfg['based_on_scope']);parent=json.loads(base.read_text())
assert cfg['watchdog']==parent['watchdog']
assert cfg['explicit_module_aliases']==parent['explicit_module_aliases']
assert h(root/'environment/build.py')==h(root.parent/'actual_protected_round_marked_whole_cut/environment/build.py')
selected={'RoundMarkerTarget':1,'RoundMarkerCore':2,'RoundMarkerMain':1,'AuditRoundMarker':1}
rows=[]
for m,k in selected.items():
    p=root/'build'/f'{m}-{k:03}.json';d=json.loads(p.read_text())
    assert d['exit_code']==0 and d['raw_exit_code']==0 and not d['watchdog_reason'] and not d['timed_out'] and not d['error']
    src=root/'source'/(m+'.lean');snap=Path(d['source_snapshot']);log=Path(d['log_path']);obj=Path(d['olean_path'])
    assert h(src)==d['source_sha256']==d['source_sha256_after']==h(snap)==d['source_snapshot_sha256']
    assert h(log)==d['log_sha256'] and h(obj)==d['olean_sha256']
    assert h(Path(d['environment_snapshot']))==d['environment_sha256']==h(root/'environment/environment.json')
    assert not re.search(r'warning:|error:|sorryAx',log.read_text())
    rows.append({'module':m,'receipt':str(p),'receipt_sha256':h(p),'source_sha256':h(src),'object_sha256':h(obj),'log_sha256':h(log),'warnings':0})
frozen='a0a978681b5b267889416e3b531eebe86de3d9c7'
raw=subprocess.check_output(['git','show',frozen+':research/git_codex/actual_round_marker_pullback/source/RoundMarkerTarget.lean'],cwd=root)
assert hashlib.sha256(raw).hexdigest()==h(root/'source/RoundMarkerTarget.lean')
log=(root/'build/AuditRoundMarker-001.log').read_text()
gate=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log)
assert gate and gate.group(2)=='0'
assert 'SUPPLIED Poincare4D.ActualRoundMarkerPullback.roundMarkerPullbackTarget_holds Poincare4D.ActualRoundMarkerPullback.roundMarkerPullbackTarget' in log
assert log.count('\nUSES ')==15
pins=[]
for scope,module,commit in [('actual_protected_round_marked_whole_cut','ProtectedRoundWholeCutMain','d3796a91c2c4a64740862c49aca59f720e49c80f'),('actual_same_g_normal_inverse_comparison','SameGNormalInverseMain','f41d8bd0d04359150ff8543f637084e214338302')]:
    p=root.parent/scope;rr=p/'build'/f'{module}-001.json';r=json.loads(rr.read_text());source=p/'source'/(module+'.lean')
    obj=next(Path(q)/(module+'.olean') for q in cfg['LEAN_PATH'].split(':') if (Path(q)/(module+'.olean')).exists())
    assert r['exit_code']==0 and h(source)==r['source_sha256']==h(Path(r['source_snapshot']))
    assert h(obj)==r['olean_sha256'] and h(Path(r['log_path']))==r['log_sha256']
    pins.append({'module':module,'source':str(source),'proof_commit':commit,'source_sha256':h(source),'object':str(obj),'object_sha256':h(obj),'receipt':str(rr),'receipt_sha256':h(rr)})
v={'status':'AUTHOR_COMPILED_ACTUAL_CURRENT_PARAMETER_INVERSE_AND_PRESCRIBED_MARKER_READING',
 'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'raw_freeze':frozen,
 'final_zero_warning_module_count':4,'final_modules':rows,'owned':int(gate.group(1)),
 'private':int(gate.group(2)),'generated':int(gate.group(3)),'actual_closure':int(gate.group(4)),
 'actual_suppliers':15,'exact_raw_suppliers':1,'direct_provider_bindings':pins,
 'same_current_Q_Dov_B_W_Rc_chi_and_actual_radius':True,'all_closed_parameters_including_zero':True,
 'pointwise_physical_Gamma_after_actual_inverse_parameter':True,
 'unit_marker_equals_actual_normalized_D_reading':True,'model_source_base_and_normal_conjugations_retained':True,
 'inverse_parameter_extended_over_whole_block_claimed':False,'integer_zero_or_Whitney_identity_claimed':False,
 'generic_raw_inputs':'Actual Q, positive actual rCut, M and actual comparison D; original-only consumer must supply these',
 'original_consumer':'CX-ORIGINAL-ROUND-MARKER-PULLBACK-20261101 actually ACKed in separate scope',
 'standard_three_axioms_only':True,'finite_guards_unchanged':True,'failed_attempts_preserved':True,
 'new_independent_semantic_review':'PENDING; prior39 independent acceptance is distinct',
 'original_theorem_complete':False}
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('PASS4ZERO ALL'+gate.group(1)+' private'+gate.group(2)+' generated'+gate.group(3)+' closure'+gate.group(4)+' std3')
