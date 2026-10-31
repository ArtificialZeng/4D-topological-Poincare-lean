#!/usr/bin/env python3
"""Actual nonlinear prescribed Gamma; bind full nonzero homotopy sources and actual providers."""
from pathlib import Path
import hashlib,json,re,subprocess
r=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
e=json.loads((r/'environment/environment.json').read_text()); paths=[Path(p) for p in e['LEAN_PATH'].split(':')]
mods=['GammaNonlinearTarget','GammaNormalRoom','GammaLoopScaling','GammaNonlinearCore','GammaNonlinearMain','AuditGammaNonlinear']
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
for m in ['SameGAnnularJetTarget','SameGAnnularJetCore','SameGAnnularJetMain','AnnularJetTarget','AnnularJetMain','ZeroFamilyRoomCore','SameGNormalInverseMain','SameGNormalInverseCore','WindingTwists','ActualIntegerFraming','CapPairingCompletionCharts']:
 o=next(x/(m+'.olean') for x in paths if (x/(m+'.olean')).exists());p=o.parent.parent;s=p/'source'/(m+'.lean')
 ds=[(a,json.loads(a.read_text())) for a in sorted((p/'build').glob(m+'-*.json'))]
 ds=[(a,d) for a,d in ds if d['exit_code']==0 and d.get('olean_sha256')==h(o) and d['source_sha256']==h(s)]
 assert ds,m
 a,d=ds[-1]
 assert h(s)==d['source_sha256_after']==h(Path(d['source_snapshot']))==d['source_snapshot_sha256']
 assert h(Path(d['log_path']))==d['log_sha256']
 providers.append(dict(module=m,source=str(s),source_sha256=h(s),receipt=str(a),effective_object=str(o),object_sha256=h(o),existing_provider_replaced=False))
(r/'environment/explicit_providers.json').write_text(json.dumps(providers,indent=2)+'\n')
raw='cac137126';p='research/git_codex/'+r.name+'/source/GammaNonlinearTarget.lean'
assert subprocess.check_output(['git','show',raw+':'+p],cwd=r)==(r/'source/GammaNonlinearTarget.lean').read_bytes()
d=json.loads(sorted((r/'build').glob('AuditGammaNonlinear-*.json'))[-1].read_text());log=Path(d['log_path']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert g
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(uses)==17 and len(set(uses))==17
assert len(re.findall(r'^SUPPLIED ',log,re.M))==1
assert 'EXACT_EXISTING_COMPLETION_CHART_ADDITION_CURRENT_NATIVE_CHART_PRESERVED' in log
v=dict(status='AUTHOR_COMPILED_ACTUAL_NONLINEAR_PRESCRIBED_GAMMA_WINDING',task_id='CX-PRESCRIBED-GAMMA-NONLINEAR-WINDING-20261101',final_zero_warning_module_count=6,final_modules=rows,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),actual_suppliers=uses,raw_freeze=raw,raw_target_count=1,independent_semantic_review='PENDING',original_theorem_complete=False,prescribed_Euler_or_zero=False,output_base_shrunk_into_same_injection_room=True,actual_nonzero_homotopy=True,actual_physical_prescribed_endpoint=True,all_times_same_U=True,tangential_base_drift_retained=True,winding='integerWinding(actual nonlinear Gamma inverse normal loop)=D.integer.value',extension_iff='HasNonzeroExtension M.sigma iff actual nonlinear Gamma winding=0',explicit_provider_count=len(providers),whole_library_rebuild=False,finite_guards_unchanged=True,failed_sources_receipts_preserved=True)
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('6 ZERO/ALL'+g[1]+'/private'+g[2]+'/generated'+g[3]+'/closure'+g[4]+'/std3/17suppliers/1raw; actual nonlinear Gamma winding, no Euler or zero claim')
