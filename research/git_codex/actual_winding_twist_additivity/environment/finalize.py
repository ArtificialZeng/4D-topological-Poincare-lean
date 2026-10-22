#!/usr/bin/env python3
"""Seal actual source-bound winding/twist proofs and exact original consumers."""
from pathlib import Path
import datetime,hashlib,json,re
root=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
accepted=[];all_receipts=[]
for rp in sorted((root/'build').glob('*.json')):
 j=json.loads(rp.read_text());all_receipts.append((rp,j))
 for pk,hk in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256'),('wrapper_snapshot','wrapper_sha256')]:assert h(Path(j[pk]))==j[hk],(rp,pk)
 assert j['source_sha256']==j['source_sha256_after'],rp
for src in sorted((root/'source').glob('*.lean')):
 candidates=[(r,j) for r,j in all_receipts if j['module']==src.stem and j['exit_code']==0 and not j.get('watchdog_reason') and j['source_sha256']==h(src)]
 assert candidates,src
 r,j=candidates[-1]
 assert h(Path(j['olean_path']))==j['olean_sha256']
 log=Path(j['log_path']).read_text();warnings=re.findall(r'^.*:\d+:\d+: warning:.*$',log,re.M)
 if src.stem!='WindingTwistTarget':assert not warnings,(src,warnings)
 if src.stem!='AuditWindingTwist':assert not re.search(r'\bsorry\b|\badmit\b|\bsorryAx\b|(?m:^\s*(?:axiom|unsafe|partial)\b)',src.read_text()),src
 accepted.append(dict(module=src.stem,source=str(src),source_sha256=h(src),receipt=str(r),receipt_sha256=h(r),object=j['olean_path'],object_sha256=j['olean_sha256'],log=j['log_path'],log_sha256=j['log_sha256'],style_warnings=warnings))
gate=next(x for x in accepted if x['module']=='AuditWindingTwist');log=Path(gate['log']).read_text()
rows=[x.split('\t') for x in log.splitlines() if x.startswith('AUDIT\t')]
modules={a:int(b) for _,a,b in (x.split('\t') for x in log.splitlines() if x.startswith('MODULE\t'))};count=int(re.findall(r'^COUNT\t(\d+)$',log,re.M)[-1])
assert count==len(rows)==sum(modules.values());assert set(modules)=={x['module'] for x in accepted if x['module']!='AuditWindingTwist'}
frozen=json.loads((root/'TARGET_FREEZE.json').read_text());assert h(Path(frozen['source']))==frozen['source_sha256'];assert h(Path(frozen['receipt']))==frozen['receipt_sha256']
assert json.loads(Path(frozen['receipt']).read_text())['finished_at']<json.loads((root/'build/LoopMultiplication-001.json').read_text())['started_at']
target=(root/'source/WindingTwistTarget.lean').read_text();consumer=(root/'source/WindingTwistConsumer.lean').read_text()
for tn,cn,rhs in [('windingProductTarget','raw_windingProduct_consumer','windingProductTarget_holds'),('actualBoundaryCoordinateTwistTarget','raw_original_boundaryCoordinateTwist_consumer','actualBoundaryCoordinateTwistTarget_holds')]:
 body=re.split(r'\nvariable |\n/--|\n\nend ',target.split('def '+tn+' : Prop :=',1)[1],1)[0].strip()
 cb=re.search(r'theorem '+cn+r'\s*:\s*([\s\S]*?)\s*:=\s*'+rhs,consumer)[1].strip();assert body.split()==cb.split(),tn
pins=[]
def pin(p):
 p=Path(p);assert p.is_file(),p
 if str(p) not in {x['path'] for x in pins}:pins.append(dict(path=str(p),sha256=h(p),size=p.stat().st_size))
s=Path('/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_integer_framing_obstruction')
for m in ['IntegerFramingTarget','CircleLiftWinding','PuncturedPhase','PuncturedWinding','SourceDiskCoordinates','ActualIntegerFraming','IntegerFramingConsumers','WindingTwists']:
 src=s/'source'/(m+'.lean');pin(src);pin(s/'objects'/(m+'.olean'))
 successes=[]
 for r in sorted((s/'build').glob(m+'-*.json')):
  j=json.loads(r.read_text())
  if j['exit_code']==0 and j['source_sha256']==h(src):successes.append((r,j))
 assert successes,m
 r,j=successes[-1];assert h(s/'objects'/(m+'.olean'))==j['olean_sha256'];pin(r);pin(j['log_path'])
for n in ['TARGET_FREEZE.json','VERIFICATION.json','SUPPLIER_PINS.json','REPORT.md','MANIFEST.json','CHECKPOINT02.json']:pin(s/n)
for p in ['/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_whitney_boundary_extension_obstruction/source/BoundaryExtension.lean','/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_whitney_boundary_framing_spec/source/WhitneyBoundaryFrameTarget.lean']:pin(p)
(root/'SOURCE_PINS.json').write_text(json.dumps(dict(method='Exact existing chosen-lift winding/linear-coordinate/extension suppliers, original sources+actual objects+successful receipts; no inherited rebuild or whole-bank census.',pins=pins),indent=2)+'\n')
status='PASS_EXISTING_WINDING_PRODUCT_AND_ACTUAL_QUOTIENT_COORDINATE_TWIST'
v=dict(status=status,verified_at=now,lean_version='Official Lean 4.35.0 darwin_aarch64',accepted=accepted,all_owned=dict(count=count,logical_math_modules=len(modules),modules=modules,private=sum('private=true' in x[2] for x in rows),internal=sum('internal=true' in x[3] for x in rows),standard_axioms=['propext','Classical.choice','Quot.sound'],rejects=['owned/custom axioms','sorryAx','unsafe','partial','implementedBy']),original_frozen_targets_unchanged=True,exact_expanded_raw_consumers=True,existing_winding_unchanged=True,actual_real_argument_sum_proved=True,arbitrary_loop_not_only_standard_twist=True,all_integer_n_including_negative=True,actual_native_total_boundary_section_continuity=True,same_actual_real_linear_coordinates=True,raw_coordinate_success_inputs=[],section_is_explicitly_changed=True,geometric_boundary_twist_realized=False,original_Whitney_prescription_preservation_claimed=False,original_obstruction_vanishing_claimed=False,attempt_receipts=len(all_receipts),failed_attempts=sum(j['exit_code']!=0 for _,j in all_receipts),watchdog_failures=sum(bool(j.get('watchdog_reason')) for _,j in all_receipts),failed_builds_preserved=True,honest_limits=['No geometric disk boundary-twist realization','No canonical Whitney boundary prescription/coherence or preservation','No original obstruction-zero conclusion','No signed coordinate independence under orientation reversal','No DET/Whitney move/2-3 cancellation/full Poincare'],git=False,new_models=False,foreign_writes=False,dependency_rebuild=False)
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
files=[]
for p in sorted(root.rglob('*')):
 if not p.is_file() or p.name in {'MANIFEST.json','READY_FOR_COMMIT.json'} or 'objects' in p.relative_to(root).parts or '__pycache__' in p.parts:continue
 files.append(dict(path=str(p.relative_to(root)),sha256=h(p),size=p.stat().st_size))
(root/'MANIFEST.json').write_text(json.dumps(dict(scope=str(root),status=status,files=files),indent=2)+'\n')
(root/'READY_FOR_COMMIT.json').write_text(json.dumps(dict(scope=str(root),status=status,manifest=str(root/'MANIFEST.json'),manifest_sha256=h(root/'MANIFEST.json'),files=len(files),git=False),indent=2)+'\n')
print(json.dumps(dict(status=status,count=count,logical_math_modules=len(modules),private=v['all_owned']['private'],internal=v['all_owned']['internal'],files=len(files),manifest_sha256=h(root/'MANIFEST.json'))))
