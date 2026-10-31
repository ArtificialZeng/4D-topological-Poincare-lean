#!/usr/bin/env python3
"""Bind the exact primitive raw, actual scoped builds and the existing Sard provider."""
from pathlib import Path
import datetime,hashlib,json,re,subprocess
r=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
e=json.loads((r/'environment/environment.json').read_text());paths=[Path(x) for x in e['LEAN_PATH'].split(':')]
mods=['RelativeNormalTarget','RelativeNormalSard','RelativeNormalFinite','RelativeNormalMain','RelativeNormalConsumer','AuditRelativeNormal']
rows=[]
for m in mods:
 ps=sorted((r/'build').glob(m+'-*.json'));p=ps[-1];d=json.loads(p.read_text());s=r/'source'/(m+'.lean')
 assert d['exit_code']==0 and not d.get('watchdog_reason') and not d.get('timed_out'),m
 assert h(s)==d['source_sha256']==d['source_sha256_after']==h(d['source_snapshot'])==d['source_snapshot_sha256'],m
 assert h(d['log_path'])==d['log_sha256'],m
 assert h(r/'environment/environment.json')==d['environment_sha256']==d['environment_sha256_after']==h(d['environment_snapshot']),m
 assert h(r/'environment/build.py')==d['wrapper_sha256'],m
 o=next(q/(m+'.olean') for q in paths if (q/(m+'.olean')).exists())
 assert h(o)==d['olean_sha256']==h(d['olean_path']),m
 assert not re.search('warning:|error:|sorryAx',Path(d['log_path']).read_text()),m
 assert subprocess.run(['git','check-ignore','--quiet',d['log_path']],cwd=r).returncode==1,m
 rows.append(dict(module=m,source=str(s),source_sha256=h(s),receipt=str(p),receipt_sha256=h(p),log=d['log_path'],log_sha256=d['log_sha256'],object=str(o),object_sha256=h(o)))
raw='cfd3753a6222e506506b92b1eb053a20f88ed1dd';rel='research/git_codex/'+r.name+'/source/RelativeNormalTarget.lean'
assert subprocess.check_output(['git','show',raw+':'+rel],cwd=r)==(r/'source/RelativeNormalTarget.lean').read_bytes()
module='DifferentialGeometry.Topology.Manifold.TransversePerturbation'
obj=next(q/'DifferentialGeometry/Topology/Manifold/TransversePerturbation.olean' for q in paths if (q/'DifferentialGeometry/Topology/Manifold/TransversePerturbation.olean').exists())
source=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Manifold/TransversePerturbation.lean')
p=Path('/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/actual_local_pair_transversality/build/DifferentialGeometry_Topology_Manifold_TransversePerturbation-001.json');d=json.loads(p.read_text())
assert d['exit_code']==0 and h(source)==d['source_sha256']==d['source_sha256_after']==h(d['source_snapshot'])==d['source_snapshot_sha256']
assert h(obj)==d['olean_sha256']==h(d['olean_path']) and h(d['log_path'])==d['log_sha256']
providers=[dict(module=module,source=str(source),source_sha256=h(source),receipt=str(p),receipt_sha256=h(p),effective_object=str(obj),resolved_object=str(obj.resolve()),object_sha256=h(obj),existing_provider_changed=False)]
# The official prebuilt Mathlib providers are pinned without rebuilding them.
mathlib=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
for mod in ['Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff','Mathlib.Topology.DiscreteSubset']:
 frag=mod.replace('.','/');o=next(q/(frag+'.olean') for q in paths if (q/(frag+'.olean')).exists());s=mathlib/(frag+'.lean')
 providers.append(dict(module=mod,source=str(s),source_sha256=h(s),effective_object=str(o),object_sha256=h(o),provenance='existing official shared Mathlib prebuild; no fresh rebuild or new source-receipt claim'))
(r/'environment/explicit_providers.json').write_text(json.dumps(providers,indent=2)+'\n')
log=Path(rows[-1]['log']).read_text();g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS 1 STD3',log);assert g
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(uses)==19 and len(set(uses))==19
assert len(re.findall(r'^SUPPLIED ',log,re.M))==1
attempts=[dict(path=str(p),**json.loads(p.read_text())) for p in sorted((r/'build').glob('*.json'))]
v=dict(status='AUTHOR_COMPILED_ACTUAL_RELATIVE_FINITE_NORMAL_REGULARIZATION',task_id='CX-RELATIVE-FINITE-NORMAL-REGULARIZATION-20261101',checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),raw_freeze=raw,final_zero_warning_module_count=6,final_modules=rows,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),required_actual_suppliers=uses,exact_raw_count=1,literal_expanded_consumer=True,official_Sard_provider_bound=True,existing_provider_count=len(providers),failed_attempts=sum(d['exit_code']!=0 for d in attempts),guard_hits=sum(bool(d.get('watchdog_reason')) for d in attempts),all_attempts_retained=True,finite_guards_unchanged=True,relative_mask_fixed_everywhere=True,uniform_distance='dist(h_v(z),h0(z)) <= norm(v) < epsilon for all z',actual_zero_differential='Dh_v(z) = beta(z) smul D(h0/beta)(z) at actual K zeros',real_small_parameter=True,actual_compact_zero_finiteness=True,empty_K_or_zeros_allowed=True,original_h0_beta_gluing_supplied=False,original_field_existence_or_Euler_or_zero_proved=False,whole_library_rebuild=False,independent_semantic_review='PENDING',original_theorem_complete=False)
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('6 ZERO/ALL'+g[1]+'/private'+g[2]+'/generated'+g[3]+'/closure'+g[4]+'/std3/19suppliers/1raw: actual small relative regular finite zero parameter; original gluing still explicit')
