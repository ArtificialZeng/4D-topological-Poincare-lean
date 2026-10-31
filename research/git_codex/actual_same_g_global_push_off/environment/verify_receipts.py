#!/usr/bin/env python3
"""Whole-source same-G push-off; bind actual owned compiles and restored chart provider."""
from pathlib import Path
import hashlib,json,re,subprocess
r=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
e=json.loads((r/'environment/environment.json').read_text()); paths=[Path(p) for p in e['LEAN_PATH'].split(':')]
mods=['SameGGlobalPushOffTarget','SameGGlobalPushOffAlgebra','SameGGlobalPushOffCore','SameGGlobalPushOffMain','AuditSameGGlobalPushOff']
rows=[]
for m in mods:
 p=sorted((r/'build').glob(m+'-*.json'))[-1];d=json.loads(p.read_text());s=r/'source'/(m+'.lean')
 assert d['exit_code']==0 and not d.get('watchdog_reason')
 assert h(s)==d['source_sha256']==d['source_sha256_after']==h(Path(d['source_snapshot']))==d['source_snapshot_sha256']
 assert h(Path(d['log_path']))==d['log_sha256']
 assert h(r/'environment/environment.json')==d['environment_sha256']==d['environment_sha256_after']==h(Path(d['environment_snapshot']))
 assert h(r/'environment/build.py')==d['wrapper_sha256']
 o=next(x/(m+'.olean') for x in paths if (x/(m+'.olean')).exists())
 assert h(o)==d['olean_sha256']==h(Path(d['olean_path']))
 assert not re.search(r'warning:|error:|sorryAx',Path(d['log_path']).read_text())
 assert subprocess.run(['git','check-ignore','--quiet',d['log_path']],cwd=r).returncode==1
 rows.append(dict(module=m,receipt=str(p),source_sha256=h(s),object_sha256=h(o),log_sha256=d['log_sha256']))
providers=[]
for m in ['SameGPushOffCellsTarget','SameGPushOffRadius','SameGPushOffGeometry','SameGPushOffCore','SameGPushOffMain','PushOffAggregateTarget','PushOffAggregateCore','PlumbingCollisionMain','CapPairingCompletionCharts']:
 o=next(x/(m+'.olean') for x in paths if (x/(m+'.olean')).exists());p=o.parent.parent;s=p/'source'/(m+'.lean')
 ds=[(a,json.loads(a.read_text())) for a in sorted((p/'build').glob(m+'-*.json'))]
 ds=[(a,d) for a,d in ds if d['exit_code']==0 and d.get('olean_sha256')==h(o) and d['source_sha256']==h(s)]
 assert ds,m
 a,d=ds[-1]
 assert h(s)==d['source_sha256_after']==h(Path(d['source_snapshot']))==d['source_snapshot_sha256']
 assert h(Path(d['log_path']))==d['log_sha256']
 providers.append(dict(module=m,source=str(s),source_sha256=h(s),receipt=str(a),effective_object=str(o),object_sha256=h(o),existing_provider_replaced=False))
(r/'environment/explicit_providers.json').write_text(json.dumps(providers,indent=2)+'\n')
raw='0e8d3af15a055bec64cf44c59841f4e360ea0f5c';p='research/git_codex/'+r.name+'/source/SameGGlobalPushOffTarget.lean'
assert subprocess.check_output(['git','show',raw+':'+p],cwd=r)==(r/'source/SameGGlobalPushOffTarget.lean').read_bytes()
d=json.loads(sorted((r/'build').glob('AuditSameGGlobalPushOff-*.json'))[-1].read_text());log=Path(d['log_path']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert g
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(uses)==16 and len(set(uses))==16
assert len(re.findall(r'^SUPPLIED ',log,re.M))==1
assert 'EXACT_EXISTING_COMPLETION_CHART_ADDITION_CURRENT_NATIVE_CHART_PRESERVED' in log
v=dict(status='AUTHOR_COMPILED_WHOLE_SOURCE_SAME_G_GLOBAL_PUSH_OFF',task_id='CX-SAME-G-GLOBAL-PUSH-OFF-20261101',final_zero_warning_module_count=5,final_modules=rows,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),actual_suppliers=uses,raw_freeze=raw,raw_target_count=1,source_and_physical_counts='2*Nat.card P.representatives',empty_family_allowed=True,whole_source_collision_classification_supplied=True,independent_semantic_review='PENDING',original_theorem_complete=False,prescribed_Gamma_Euler_or_zero=False,failed_audit_001_preserved=True,repair='Explicit import of already source-bound CapPairingCompletionCharts; current NativeInteriorCharts unchanged; no constants skipped, all closure retained.',explicit_provider_count=len(providers),whole_library_rebuild=False,finite_guards_unchanged=True)
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('5 ZERO/ALL'+g[1]+'/private'+g[2]+'/generated'+g[3]+'/closure'+g[4]+'/std3/16suppliers/1raw; explicit existing chart restoration verified')
