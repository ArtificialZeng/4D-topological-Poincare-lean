#!/usr/bin/env python3
"""Bind actual raw/source/build/log/object bytes and direct existing suppliers."""
from pathlib import Path
import datetime,hashlib,json,re,subprocess
r=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
e=json.loads((r/'environment/environment.json').read_text());paths=[Path(x) for x in e['LEAN_PATH'].split(':')]
mods=['NormalGermFootTarget','NormalGermFootCore','NormalGermFootMain','NormalGermFootConsumer','AuditNormalGermFoot']
rows=[]
for m in mods:
 p=sorted((r/'build').glob(m+'-*.json'))[-1];d=json.loads(p.read_text());s=r/'source'/(m+'.lean')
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
raw='06058a5fd8a0912c9eb082bb551aa15691df7108';rel='research/git_codex/'+r.name+'/source/NormalGermFootTarget.lean'
assert subprocess.check_output(['git','show',raw+':'+rel],cwd=r)==(r/'source/NormalGermFootTarget.lean').read_bytes()
providers=[]
for m in ['SameGAnnularJetCore','AnnularJetAlgebra','SameGNormalInverseCore','GlobalPlumbingTarget','FinitePlumbingRoomsTarget','IsolatedDoublePointTarget']:
 o=next(q/(m+'.olean') for q in paths if (q/(m+'.olean')).exists());sr=o.parent.parent;s=sr/'source'/(m+'.lean')
 ds=[]
 for p in sorted((sr/'build').glob(m+'-*.json')):
  d=json.loads(p.read_text())
  if d.get('exit_code')==0 and d.get('source_sha256')==h(s) and d.get('olean_sha256')==h(o):ds.append((p,d))
 assert ds,m
 p,d=ds[-1]
 assert h(s)==d['source_sha256']==d['source_sha256_after']==h(d['source_snapshot'])==d['source_snapshot_sha256'],m
 assert h(o)==h(d['olean_path']) and h(d['log_path'])==d['log_sha256'],m
 repo=next(a for a in s.parents if (a/'.git').exists())
 pin=subprocess.check_output(['git','log','-1','--format=%H','--',str(s.relative_to(repo))],cwd=repo).decode().strip()
 assert pin,m
 assert subprocess.check_output(['git','show',pin+':'+str(s.relative_to(repo))],cwd=repo)==s.read_bytes(),m
 providers.append(dict(module=m,source=str(s),source_sha256=h(s),git_pin=pin,receipt=str(p),receipt_sha256=h(p),effective_object=str(o),resolved_object=str(o.resolve()),object_sha256=h(o),existing_provider_changed=False))
mathlib=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
for mod in ['Mathlib.Analysis.Calculus.ContDiff.Defs','Mathlib.Analysis.Calculus.ContDiff.Comp','Mathlib.Topology.Compactness.Compact','Mathlib.Analysis.Normed.Module.RCLike.Real']:
 frag=mod.replace('.','/');o=next(q/(frag+'.olean') for q in paths if (q/(frag+'.olean')).exists());s=mathlib/(frag+'.lean')
 providers.append(dict(module=mod,source=str(s),source_sha256=h(s),effective_object=str(o),object_sha256=h(o),provenance='existing official shared Mathlib prebuild; no fresh rebuild or new source-receipt claim'))
(r/'environment/explicit_providers.json').write_text(json.dumps(providers,indent=2)+'\n')
log=Path(rows[-1]['log']).read_text();g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS 1 STD3',log);assert g
uses=re.findall(r'^USES (.+)$',log,re.M);assert len(uses)==18 and len(set(uses))==18
assert len(re.findall(r'^SUPPLIED ',log,re.M))==1
attempts=[dict(path=str(p),**json.loads(p.read_text())) for p in sorted((r/'build').glob('*.json'))]
v=dict(status='AUTHOR_COMPILED_ACTUAL_ORIGINAL_NORMAL_GERM_FOOT_INPUTS',task_id='CX-ORIGINAL-NORMAL-GERM-FOOT-INPUTS-20261101',checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),raw_freeze=raw,final_zero_warning_module_count=5,final_modules=rows,owned=int(g[1]),private=int(g[2]),generated=int(g[3]),actual_closure=int(g[4]),required_actual_suppliers=uses,exact_raw_count=1,literal_expanded_consumer=True,existing_provider_count=len(providers),failed_attempts=sum(d['exit_code']!=0 for d in attempts),guard_hits=sum(bool(d.get('watchdog_reason')) for d in attempts),all_attempts_retained=True,finite_guards_unchanged=True,germ_literal='normalBlock Dov.coordinates z 1; evaluate fderiv at(z,0) on derivative vector(0,1)',germ_whole_original_open_annulus=True,germ_infinity_smooth_nonzero_and_actual_reading=True,feet_literal='UNION all original P.representatives of both translated CLOSED G.delta disks',all_whole_original_feet_compact_interior_circle_disjoint=True,empty_representatives_allowed=True,protected_whole_disk_field_exists=False,original_Euler_or_zero_or_Whitney_identity_proved=False,whole_library_rebuild=False,independent_semantic_review='PENDING',original_theorem_complete=False)
(r/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print('5 ZERO/ALL'+g[1]+'/private'+g[2]+'/generated'+g[3]+'/closure'+g[4]+'/std3/18suppliers/1raw: actual original infinity-smooth nonzero boundary germ and entire compact interior feet; no whole-field or zero claim')
