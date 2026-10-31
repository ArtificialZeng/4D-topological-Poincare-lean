#!/usr/bin/env python3
"""Actual nonlinear prescribed Gamma; bind full nonzero homotopy sources and actual providers."""
from pathlib import Path
import hashlib,json,re,subprocess
r=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
e=json.loads((r/'environment/environment.json').read_text()); paths=[Path(p) for p in e['LEAN_PATH'].split(':')]
mods=['BoundaryIntegerDegreeTarget','BoundaryIntegerDegreeCore','BoundaryIntegerDegreeMain','AuditBoundaryIntegerDegree']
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
for m in ['CircleLiftWinding','PuncturedWinding','PuncturedPhase']:
 o=next(x/(m+'.olean') for x in paths if (x/(m+'.olean')).exists());p=o.parent.parent;s=p/'source'/(m+'.lean')
 ds=[(a,json.loads(a.read_text())) for a in sorted((p/'build').glob(m+'-*.json'))]
 ds=[(a,d) for a,d in ds if d['exit_code']==0 and d.get('olean_sha256')==h(o) and d['source_sha256']==h(s)]
 assert ds,m
 a,d=ds[-1]
 assert h(s)==d['source_sha256_after']==h(Path(d['source_snapshot']))==d['source_snapshot_sha256']
 assert h(Path(d['log_path']))==d['log_sha256']
 providers.append(dict(module=m,source=str(s),source_sha256=h(s),receipt=str(a),effective_object=str(o),object_sha256=h(o),existing_provider_replaced=False))
(r/'environment/explicit_providers.json').write_text(json.dumps(providers,indent=2)+'\n')
raw='9203cd64f0f434e53dda1ffa8fa9e82df63a2efa';p='research/git_codex/'+r.name+'/source/BoundaryIntegerDegreeTarget.lean'
assert subprocess.check_output(['git','show',raw+':'+p],cwd=r)==(r/'source/BoundaryIntegerDegreeTarget.lean').read_bytes()
d=json.loads(sorted((r/'build').glob('AuditBoundaryIntegerDegree-*.json'))[-1].read_text());log=Path(d['log_path']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert g
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(uses)==11 and len(set(uses))==11
assert len(re.findall(r'^SUPPLIED ',log,re.M))==3
manifest=r.parent/'actual_original_immersion_cap_pair/environment/compatibility-overlay.json'
old=json.loads(manifest.read_text());library=[]
formal=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal')
for m in ['Poincare4D.CircleDegreeWinding','Poincare4D.ComplexBoundaryDegree','Poincare4D.NativeWindingTransport']:
 rel=m.replace('.','/')+'.olean';o=next(x/rel for x in paths if (x/rel).exists());row=next(x for x in old if x.get('module')==rel)
 assert h(o)==row['sha256']==h(Path(row['replacement']))
 src=formal/(m.replace('.','/')+'.lean');assert src.exists()
 library.append(dict(module=m,effective_object=str(o),object_sha256=h(o),archived_manifest=str(manifest),archived_manifest_sha256=h(manifest),current_source_inspected=str(src),current_source_sha256=h(src),provider_changed_this_run=False,compile_receipt_scope='Existing inherited compatibility cache; old object pin verified. No fresh source rebuild or fresh source-to-object compilation receipt claimed for these library providers. Public target types and actual dependency proof closure checked by fresh owned gate.'))
(r/'environment/inherited_library_providers.json').write_text(json.dumps(library,indent=2)+'\n')
v=dict(status='AUTHOR_COMPILED_ACTUAL_BOUNDARY_INTEGER_DEGREE_BRIDGE_WITH_INHERITED_PROVIDER_PINS',task_id='CX-ACTUAL-BOUNDARY-INTEGER-DEGREE-BRIDGE-20261101',final_zero_warning_module_count=4,final_modules=rows,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),actual_suppliers=uses,raw_freeze=raw,raw_target_count=3,independent_semantic_review='PENDING',original_theorem_complete=False,prescribed_Euler_or_zero=False,actual_boundary_loop='u maps to original f(r*u), not just a model phase',actual_lift_endpoint_native_winding_compared=True,pointwise_source_target_phase_and_base_loop_compared=True,actual_regular_zero_index_equals_integer=True,modern_source_bound_provider_count=len(providers),inherited_cached_library_providers=library,provider_limitations_explicit=True,whole_library_rebuild=False,finite_guards_unchanged=True,failed_sources_receipts_preserved=True)
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('4 ZERO/ALL'+g[1]+'/private'+g[2]+'/generated'+g[3]+'/closure'+g[4]+'/std3/11suppliers/3raw; actual boundary-degree integer bridge;3 inherited library cache limits explicit')
