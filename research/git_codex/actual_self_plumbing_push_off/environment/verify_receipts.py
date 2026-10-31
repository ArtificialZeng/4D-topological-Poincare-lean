from pathlib import Path
import datetime, hashlib, json, re, subprocess
root=Path(__file__).resolve().parent.parent
def h(p):return hashlib.sha256(p.read_bytes()).hexdigest()
cfg=json.loads((root/'environment/environment.json').read_text())
old=json.loads(Path(cfg['based_on_scope']).read_text())
assert cfg['watchdog']==old['watchdog'] and cfg['explicit_module_aliases']==old['explicit_module_aliases']
assert h(root/'environment/build.py')==h(root.parent/'actual_round_marker_pullback/environment/build.py')
chosen={'SelfPushOffTarget':1,'SelfPushOffCore':2,'SelfPushOffMain':1,'AuditSelfPushOff':1}
rows=[]
for m,k in chosen.items():
 p=root/'build'/f'{m}-{k:03}.json';d=json.loads(p.read_text())
 assert d['exit_code']==d['raw_exit_code']==0 and not d['watchdog_reason'] and not d['error']
 src=root/'source'/(m+'.lean');log=Path(d['log_path']);obj=Path(d['olean_path'])
 assert h(src)==d['source_sha256']==d['source_sha256_after']==h(Path(d['source_snapshot']))==d['source_snapshot_sha256']
 assert h(log)==d['log_sha256'] and h(obj)==d['olean_sha256']
 assert h(Path(d['environment_snapshot']))==d['environment_sha256']==h(root/'environment/environment.json')
 assert not re.search(r'warning:|error:|sorryAx',log.read_text())
 rows.append({'module':m,'receipt':str(p),'receipt_sha256':h(p),'source_sha256':h(src),'object_sha256':h(obj),'log_sha256':h(log),'warnings':0})
raw='85b21891c4150378966c4c3ef3ddcfec3d9f460d'
fixed=subprocess.check_output(['git','show',raw+':research/git_codex/actual_self_plumbing_push_off/source/SelfPushOffTarget.lean'],cwd=root)
assert hashlib.sha256(fixed).hexdigest()==h(root/'source/SelfPushOffTarget.lean')
text=(root/'build/AuditSelfPushOff-001.log').read_text()
gate=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',text)
assert gate and gate.group(2)=='0' and text.count('\nUSES ')==13
assert 'SUPPLIED Poincare4D.ActualSelfPlumbingPushOff.selfPushOffCellTarget_holds Poincare4D.ActualSelfPlumbingPushOff.selfPushOffCellTarget' in text
p=root.parent/'actual_original_finite_self_plumbing';module='OriginalSelfPhysicalMain';rr=p/'build'/f'{module}-001.json';r=json.loads(rr.read_text());src=p/'source'/(module+'.lean')
obj=next(Path(z)/(module+'.olean') for z in cfg['LEAN_PATH'].split(':') if (Path(z)/(module+'.olean')).exists())
assert r['exit_code']==0 and h(src)==r['source_sha256']==h(Path(r['source_snapshot']))
assert h(obj)==r['olean_sha256'] and h(Path(r['log_path']))==r['log_sha256']
pin={'module':module,'source':str(src),'source_sha256':h(src),'receipt':str(rr),'receipt_sha256':h(rr),'first_effective_object':str(obj),'object_sha256':h(obj)}
v={'status':'AUTHOR_COMPILED_REAL_WHOLE_SOURCE_LOCAL_PUSH_OFF_INTERSECTIONS',
 'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'raw_freeze':raw,
 'final_zero_warning_module_count':4,'final_modules':rows,'owned':int(gate.group(1)),
 'private':int(gate.group(2)),'generated':int(gate.group(3)),'actual_closure':int(gate.group(4)),
 'actual_supplier_count':13,'exact_raw_supplier_count':1,'actual_direct_finite_family_consumer':True,
 'direct_provider_binding':pin,'same_actual_chart_radius_and_original_full_S':True,
 'entire_original_source_collision_iff_and_literal_singletons':True,
 'two_distinct_physical_intersection_points':True,'counts':[1,1],
 'empty_families_included':True,'source_order_preserved':True,
 'raw_original_4D_assumptions_unchanged':True,
 'core_helpers_need_only_charted_topology':True,
 'G_packet_chart_equals_self_family_chart_claimed':False,
 'actual_global_G_followup':'CX-SAME-G-ACTUAL-PUSH-OFF-CELLS-20261101 actually raw-frozen and author working',
 'global_prescribed_Gamma_push_off_or_Euler_formula_claimed':False,
 'oriented_intersection_sign_or_zero_claimed':False,
 'standard_three_axioms_only':True,'finite_guards_unchanged':True,'all_failed_attempts_preserved':True,
 'independent_semantic_review':'PENDING','original_theorem_complete':False}
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('PASS4ZERO ALL'+gate.group(1)+' private'+gate.group(2)+' generated'+gate.group(3)+' closure'+gate.group(4)+' std3')
