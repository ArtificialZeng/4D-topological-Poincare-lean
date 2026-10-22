#!/usr/bin/env python3
"""Validate exact current own builds and three directly used supplier objects."""
from pathlib import Path
import json,hashlib,datetime,re
r=Path(__file__).resolve().parent.parent
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
write=lambda p,j:p.write_text(json.dumps(j,indent=2)+'\n')
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
config=json.loads((r/'environment/environment.json').read_text());prefixes=list(map(Path,config['LEAN_PATH'].split(':')))
resolve=lambda m:next(p/(m.replace('.','/')+'.olean') for p in prefixes if (p/(m.replace('.','/')+'.olean')).exists())
modules=['MixedMasterStabilityTarget','MixedMasterStability','MixedMasterStabilityConsumer','AuditMixedMasterStability'];owned=[];warnings=0
for m in modules:
 s=r/'source'/(m+'.lean');o=r/'objects'/(m+'.olean');accepted=[]
 for p in sorted((r/'build').glob(m+'-*.json')):
  j=json.loads(p.read_text())
  if j['exit_code']==0 and j['source_sha256']==hashof(s):accepted.append((p,j))
 assert accepted,m
 p,j=accepted[-1];log=Path(j['log_path'])
 assert j['source_sha256']==j['source_sha256_after']==hashof(s)
 assert j['source_snapshot_sha256']==hashof(Path(j['source_snapshot']))==hashof(s)
 assert j['environment_sha256']==j['environment_sha256_after']==hashof(Path(j['environment_snapshot']))
 assert j['olean_sha256']==hashof(o) and resolve(m)==o
 assert j['log_sha256']==hashof(log) and not j['timed_out'] and j['watchdog_reason'] is None
 w=len(re.findall(r'^.*warning:',log.read_text(),re.M));warnings+=w
 owned.append(dict(module=m,source=str(s),source_sha256=hashof(s),object=str(o),object_sha256=hashof(o),receipt=str(p),receipt_sha256=hashof(p),accepted_warnings=w,first_resolution=True))
suppliers=[]
for scope,m,rn in [(r.parent/'actual_fixed_sheet_transverse_step','FixedSheetTarget','FixedSheetTarget-001.json'),(r.parent/'finite_native_patch_family','FinitePatchAlgebra','FinitePatchAlgebra-002.json')]:
 s=scope/'source'/(m+'.lean');o=scope/'objects'/(m+'.olean');p=scope/'build'/rn;j=json.loads(p.read_text())
 assert j['exit_code']==0 and j['source_sha256']==hashof(s) and j['olean_sha256']==hashof(o) and resolve(m)==o
 suppliers.append(dict(module=m,source=str(s),source_sha256=hashof(s),object=str(o),object_sha256=hashof(o),receipt=str(p),receipt_sha256=hashof(p),first_resolution=True))
libroot=Path('/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/actual_local_pair_transversality');libv=libroot/'SUPPLIER_VERIFICATION.json';v=json.loads(libv.read_text());b=next(b for b in v['suppliers'] if b['module']=='DifferentialGeometry.Topology.Manifold.Coincidences');s=Path(b['source']);o=Path(b['olean']);p=libroot/b['receipt'];j=json.loads(p.read_text())
assert hashof(s)==b['source_sha256'] and hashof(o)==b['olean_sha256'] and hashof(p)==b['receipt_sha256'] and resolve(b['module'])==o and j['exit_code']==0
suppliers.append(dict(module=b['module'],source=str(s),source_sha256=hashof(s),object=str(o),object_sha256=hashof(o),receipt=str(p),receipt_sha256=hashof(p),first_resolution=True,existing_unchanged_supplier_record=str(libv),supplier_record_sha256=hashof(libv)))
write(r/'SOURCE_PINS.json',dict(verified_at=now,owned=owned,direct_suppliers=suppliers,no_supplier_rebuild=True))
freeze=json.loads((r/'TARGET_FREEZE.json').read_text());assert freeze['source_sha256']==hashof(r/'source/MixedMasterStabilityTarget.lean')
t=(r/'source/MixedMasterStabilityTarget.lean').read_text();c=(r/'source/MixedMasterStabilityConsumer.lean').read_text()
raw_equal={}
for decl,name,end in [('mixedMasterStabilityTarget','original_mixed_stability_literal_raw_consumer','/-- An actual'),('mixedMasterOpenGateTarget','original_mixed_open_gate_literal_raw_consumer','\nend ')]:
 body=t.split('def '+decl+' : Prop :=',1)[1].split(end,1)[0].strip();cb=c.split('theorem '+name+' :\n',1)[1].split(' := by',1)[0].strip();assert body==cb;raw_equal[decl]=True
log=(r/'build/AuditMixedMasterStability-001.log').read_text();assert 'ACTUAL_GENERIC_FIXED_SPHERE_MIXED_MASTER_STABILITY_ALL_OWNED_STD3_SAFETY_PASS' in log
entries=[l.split('\t') for l in log.splitlines() if l.startswith('OWNED\t')];counts={v[1]:int(v[2]) for v in (l.split('\t') for l in log.splitlines() if l.startswith('MODULE\t'))};assert sum(counts.values())==len(entries)
rs=[json.loads(p.read_text()) for p in (r/'build').glob('*.json')]
v=dict(status='PROVED_GENERIC_NATIVE_MIXED_STABILITY_WITH_FIXED_ORIGINAL_SPHERE',verified_at=now,official_lean='4.35.0',target_unchanged_after_freeze=True,raw_literal_body_byte_equal=raw_equal,all_owned=len(entries),math_modules=sum(x>0 for x in counts.values()),module_counts=counts,private=sum(e[3]=='true' for e in entries),generated=sum(e[4]=='true' for e in entries),accepted_warnings=warnings,compiler_attempts=len(rs),successes=sum(j['exit_code']==0 for j in rs),failed_attempts_preserved=sum(j['exit_code']!=0 for j in rs),watchdog_kills=sum(j['watchdog_reason'] is not None for j in rs),gate_receipt='build/AuditMixedMasterStability-001.json',gate_receipt_sha256=hashof(r/'build/AuditMixedMasterStability-001.json'),axiom_allowlist=['propext','Classical.choice','Quot.sound'],all_owned_safe_nonpartial_no_implementedBy_no_axiom=True,watchdog=config['watchdog'],no_supplier_rebuild=True,no_new_sard=True,no_model_launch=True,not_claimed=['production of old mixed transversality','no mixed triples','new boundary cleanliness','full protected disk consumer','geometric dual','DET','Casson standardness','final Poincare'])
write(r/'VERIFICATION.json',v)
write(r/'HANDOFF.json',dict(status=v['status'],import_module='MixedMasterStability',namespace='Poincare4D.ActualMixedMasterStability',producer_names=['mixedMasterStabilityTarget_holds','mixed_stability_ball','mixedMasterOpenGateTarget_holds'],finite_consumer_import='MixedMasterStabilityConsumer',finite_consumer_name='finite_master_mixed_stability_ball',objects=str(r/'objects'),gate_receipt=v['gate_receipt'],all_owned=v['all_owned'],next_actual_consumer='Intersect this eventual/open mixed-transversality gate with generic-rank/no-triple/boundary-clean gates for the same preselected two-bump finite master family. The fixed original g is never replaced.'))
print(json.dumps({k:v[k] for k in ['all_owned','math_modules','private','generated','accepted_warnings','compiler_attempts','failed_attempts_preserved','watchdog_kills']},indent=2))
