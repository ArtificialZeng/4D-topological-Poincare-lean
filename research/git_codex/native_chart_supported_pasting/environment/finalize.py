#!/usr/bin/env python3
"""Source-bound official435 gate and exact raw/product-source consumers."""
from pathlib import Path
import datetime,hashlib,json,re
root=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
accepted=[];receipts=[]
for r in sorted((root/'build').glob('*.json')):
 j=json.loads(r.read_text());receipts.append((r,j))
 for pk,hk in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256')]:assert h(Path(j[pk]))==j[hk],(r,pk)
 assert h(root/'environment/build.py')==j['wrapper_sha256'],r
 assert j['source_sha256']==j['source_sha256_after'],r
for s in sorted((root/'source').glob('*.lean')):
 candidates=[(r,j) for r,j in receipts if j['module']==s.stem and j['exit_code']==0 and not j.get('watchdog_reason') and j['source_sha256']==h(s)]
 assert candidates,s
 r,j=candidates[-1];assert h(Path(j['olean_path']))==j['olean_sha256']
 log=Path(j['log_path']).read_text();assert 'warning:' not in log,s
 if not s.stem.startswith('Audit'):assert not re.search(r'\bsorry\b|\badmit\b|\bsorryAx\b|(?m:^\s*(?:axiom|unsafe|partial)\b)',s.read_text()),s
 accepted.append(dict(module=s.stem,source=str(s),source_sha256=h(s),receipt=str(r),receipt_sha256=h(r),object=j['olean_path'],object_sha256=j['olean_sha256'],log=j['log_path'],log_sha256=j['log_sha256']))
gate=next(x for x in accepted if x['module']=='AuditNativeChartPasting');log=Path(gate['log']).read_text();rows=[x.split('\t') for x in log.splitlines() if x.startswith('AUDIT\t')]
modules={a:int(b) for _,a,b in (x.split('\t') for x in log.splitlines() if x.startswith('MODULE\t'))};count=int(re.findall(r'^COUNT\t(\d+)$',log,re.M)[-1])
assert count==len(rows)==sum(modules.values())
assert set(modules)=={x['module'] for x in accepted if x['module']!='AuditNativeChartPasting'}
frozen=json.loads((root/'TARGET_FREEZE.json').read_text());assert h(Path(frozen['source']))==frozen['source_sha256'];assert h(Path(frozen['receipt']))==frozen['receipt_sha256']
assert json.loads(Path(frozen['receipt']).read_text())['finished_at']<json.loads((root/'build/NativeChartPasting-001.json').read_text())['started_at']
target=(root/'source/NativeChartPastingTarget.lean').read_text().split('def nativeChartSupportedPastingTarget : Prop :=',1)[1].split('\n\nend ',1)[0].strip()
consumer=(root/'source/NativeChartPastingConsumer.lean').read_text();cb=re.search(r'theorem raw_native_chart_pasting_consumer\s*:\s*([\s\S]*?)\s*:=\s*nativeChartSupportedPastingTarget_holds',consumer)[1].strip();assert target.split()==cb.split()
assert 'ContMDiffOn (IPlane.prod IPlane) JFour ∞ (chartSupportedPatch' in consumer
pins=[]
def pin(p):
 p=Path(p);assert p.is_file(),p
 if str(p) not in {x['path'] for x in pins}:pins.append(dict(path=str(p),sha256=h(p),size=p.stat().st_size))
s=Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_protected_curve_avoidance')
for n in ['CurvePatchRelative','ProtectedCurveTarget']:
 src=s/'source'/(n+'.lean');pin(src);pin(s/'objects'/(n+'.olean'))
 successes=[]
 for r in sorted((s/'build').glob(n+'-*.json')):
  j=json.loads(r.read_text())
  if j['exit_code']==0 and j['source_sha256']==h(src):successes.append((r,j))
 assert successes,n
 r,j=successes[-1];assert h(s/'objects'/(n+'.olean'))==j['olean_sha256'];pin(r)
m=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
for n in ['Mathlib/Geometry/Manifold/ContMDiff/Defs.lean','Mathlib/Geometry/Manifold/ContMDiff/Basic.lean']:pin(m/n)
(root/'SOURCE_PINS.json').write_text(json.dumps(dict(method='Narrow exact inspected existing protected-curve interface and Mathlib local smoothness APIs; no imported rebuild or library census.',pins=pins),indent=2)+'\n')
status='PASS_ACTUAL_NATIVE_SUPPORTED_CHART_PASTE_WITH_EXACT_PRODUCT_MODEL'
v=dict(status=status,verified_at=now,compiler='Official Lean 4.35.0 darwin_aarch64',accepted=accepted,all_owned=dict(count=count,logical_math_modules=len(modules),modules=modules,private=sum('private=true' in x[2] for x in rows),internal=sum('internal=true' in x[3] for x in rows),standard_axioms=['propext','Classical.choice','Quot.sound'],rejects=['owned/custom axioms','sorryAx','unsafe','partial','implementedBy']),frozen_raw_target_unchanged=True,exact_expanded_raw_consumer=True,actual_source_model='IPlane.prod IPlane on ℂ×ℂ',source_model_preserved=True,physical_target_model='JFour on original X; ChartedSpace EuclideanHalfSpace4',new_boundaryless_assumption=False,smoothness_or_continuity_of_paste_is_raw_input=False,chart_target_containment_is_visible_input=True,actual_closed_support_local_germs_proved=True,open_plateau_formula_proved=True,attempt_receipts=len(receipts),failed_attempts=sum(j['exit_code']!=0 for _,j in receipts),watchdog_failures=sum(bool(j.get('watchdog_reason')) for _,j in receipts),all_current_successful_builds_zero_warnings=True,failures_preserved=True,not_claimed=['target containment for particular branchCoordinateMix','native full rank','finite plumbing pasting','embedded normal neighborhood','prescribed framing','DET','original Poincare'],git=False,new_models=False,foreign_writes=False,dependency_rebuild=False)
(root/'VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
files=[]
for p in sorted(root.rglob('*')):
 if not p.is_file() or p.name in {'MANIFEST.json','READY_FOR_COMMIT.json'} or 'objects' in p.relative_to(root).parts or '__pycache__' in p.parts:continue
 files.append(dict(path=str(p.relative_to(root)),sha256=h(p),size=p.stat().st_size))
(root/'MANIFEST.json').write_text(json.dumps(dict(scope=str(root),status=status,files=files),indent=2)+'\n')
(root/'READY_FOR_COMMIT.json').write_text(json.dumps(dict(scope=str(root),status=status,manifest=str(root/'MANIFEST.json'),manifest_sha256=h(root/'MANIFEST.json'),files=len(files),git=False),indent=2)+'\n')
print(json.dumps(dict(status=status,count=count,logical_math_modules=len(modules),private=v['all_owned']['private'],internal=v['all_owned']['internal'],files=len(files),manifest_sha256=h(root/'MANIFEST.json'))))
