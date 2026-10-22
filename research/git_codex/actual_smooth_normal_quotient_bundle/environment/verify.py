#!/usr/bin/env python3
"""Finite source-bound release verification; never rebuild any Lean module."""
from pathlib import Path
import datetime,hashlib,json,re,shutil,subprocess,traceback
r=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
now=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
ids=[int(p.stem.rsplit('-',1)[1]) for p in (r/'evidence').glob('verification-attempt-*.json')]
attempt=r/'evidence'/f'verification-attempt-{max(ids,default=0)+1:03d}.json';result={'started_at':now(),'scope':str(r)}
def capture(src,dst):
 dst.parent.mkdir(parents=True,exist_ok=True)
 if dst.exists():assert sha(src)==sha(dst),dst
 else:shutil.copyfile(src,dst)
 return {'path':str(dst),'sha256':sha(dst),'size':dst.stat().st_size}
try:
 assert not (r/'MANIFEST.json').exists(),'Already sealed'
 cfg=json.loads((r/'environment/environment.json').read_text())
 v=subprocess.run([cfg['lean'],'--version'],capture_output=True,text=True,timeout=10)
 assert v.returncode==0 and 'Lean (version 4.35.0,' in v.stdout and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in v.stdout
 (r/'evidence/compiler-version.txt').write_text(v.stdout)
 for file in ['TARGET_FREEZE.json','CP3_TARGET_FREEZE.json']:
  f=json.loads((r/file).read_text());assert sha(Path(f['source']))==f['sha256'],file
 f=json.loads((r/'CP3_TARGET_FREEZE.json').read_text());assert sha(Path(f['prerequisite_checkpoint']))==f['prerequisite_checkpoint_sha256']
 receipts={};history=[]
 for p in sorted((r/'build').glob('*.json')):
  j=json.loads(p.read_text())
  for k,h in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256'),('wrapper_snapshot','wrapper_sha256')]:assert sha(Path(j[k]))==j[h],(p,k)
  assert j['source_snapshot_sha256']==j['source_sha256']
  c=json.loads(Path(j['environment_snapshot']).read_text());assert c['lean']==j['command'][0]==cfg['lean']
  assert c['watchdog']['timeout_seconds']==240 and c['watchdog']['rss_limit_bytes']==5368709120
  assert '-DmaxHeartbeats=8000000' in j['command']
  stable=all(j[k]==j[k+'_after'] for k in ['source_sha256','environment_sha256','wrapper_sha256'])
  history.append({'receipt':str(p),'receipt_sha256':sha(p),'module':j['module'],'exit_code':j['exit_code'],'watchdog_reason':j['watchdog_reason'],'in_run_inputs_stable':stable,'peak_rss_bytes':j['peak_rss_bytes'],'source_sha256':j['source_sha256'],'log_sha256':j['log_sha256']});receipts[p]=j
 accepted=[]
 for src in sorted((r/'source').glob('*.lean')):
  choices=[(p,j) for p,j in receipts.items() if j['module']==src.stem and j['exit_code']==0 and j['source_sha256']==sha(src) and all(j[k]==j[k+'_after'] for k in ['source_sha256','environment_sha256','wrapper_sha256'])]
  assert choices,('No passing current-source receipt',src)
  p,j=max(choices,key=lambda a:int(a[0].stem.rsplit('-',1)[1]));assert sha(Path(j['olean_path']))==j['olean_sha256']
  assert not j['watchdog_reason'] and j['peak_rss_bytes']<=cfg['watchdog']['rss_limit_bytes']
  dst=r/'evidence/accepted'/p.stem
  bound={k:capture(f,dst/f.name) for k,f in [('source',src),('receipt',p),('log',Path(j['log_path'])),('object',Path(j['olean_path'])),('environment',Path(j['environment_snapshot'])),('wrapper',Path(j['wrapper_snapshot']))]}
  accepted.append({'module':src.stem,'source':str(src),'source_sha256':sha(src),'receipt':str(p),'receipt_sha256':sha(p),'olean_sha256':j['olean_sha256'],'immutable':bound})
 amap={a['module']:a for a in accepted};a=amap['AuditSmoothNormalBundle'];j=receipts[Path(a['receipt'])]
 log=Path(j['log_path']).read_text();mods={m:int(n) for m,n in re.findall(r'^MODULE\t([^\t\n]+)\t(\d+)$',log,re.M)};lines=[l for l in log.splitlines() if l.startswith('AUDIT\t')];count=int(re.search(r'^COUNT\t(\d+)$',log,re.M).group(1))
 assert set(mods)==set(amap)-{'AuditSmoothNormalBundle','Probe'}
 assert count==len(lines)==sum(mods.values()) and not any('sorryAx' in l for l in lines)
 for name in ['actualSmoothNormalQuotientTarget_holds','exact_raw_smooth_normal_quotient_consumer','actualSmoothNativeQuotientTarget_holds','nativeQuotient_contMDiff','localNormalLift_contMDiffOn','localNormalLift_quotient_coordinates']:
  assert name+"' depends on axioms:" in log,name
 # Imported own objects must be the accepted ones and predate each consumer compilation.
 paths=[Path(p) for p in cfg['LEAN_PATH'].split(':')]
 for a in accepted:
  j=receipts[Path(a['receipt'])]
  for dep in re.findall(r'^import (\w+)$',Path(a['source']).read_text(),re.M):
   if dep in amap:
    dj=receipts[Path(amap[dep]['receipt'])];assert dj['finished_at']<=j['started_at'],(dep,a['module'])
    obj=next(p/(dep+'.olean') for p in paths if (p/(dep+'.olean')).exists());assert sha(obj)==dj['olean_sha256']
 for name,n in [('CHECKPOINT01.json',47),('CHECKPOINT02.json',59),('CHECKPOINT03.json',count)]:
  cp=json.loads((r/name).read_text());assert cp['gate_count']==n
  for a in cp['accepted']:
   for f in a['immutable'].values():assert sha(Path(f['path']))==f['sha256']
   if a['module']!='AuditSmoothNormalBundle':assert amap[a['module']]['source_sha256']==a['source_sha256']
 pins=json.loads((r/'SUPPLIER_PINS.json').read_text());assert len(pins['pins'])==7
 for pin in pins['pins']:
  for k,h in [('source','source_sha256'),('olean','olean_sha256'),('receipt','receipt_sha256')]:assert sha(Path(pin[k]))==pin[h]
  for f in pin['captured'].values():assert sha(Path(f['path']))==f['sha256']
 for k in ['predecessor_manifest','inherited_supplier_pins']:
  p=pins[k];assert sha(Path(p['path']))==p['sha256']
 inherited=json.loads(Path(pins['inherited_supplier_pins']['path']).read_text())
 for pin in inherited['pins']:
  for k,h in [('source','source_sha256'),('olean','olean_sha256'),('receipt','receipt_sha256')]:assert sha(Path(pin[k]))==pin[h]
 result.update(status='PASS_FROZEN_CP1_CP2_AND_CP3_TARGETS_ALL_OWNED_STD3_SAFETY',finished_at=now(),compiler_version=v.stdout.strip(),mathematical_modules=len(mods),selected_modules=len(accepted),gate_count=count,private_declarations=sum('private=true' in l for l in lines),generated_internal_declarations=sum('internal=true' in l for l in lines),historical_lean_attempts=len(history),failed_lean_attempts=sum(h['exit_code']!=0 for h in history),watchdog_failures=sum(bool(h['watchdog_reason']) for h in history),unstable_input_attempts=sum(not h['in_run_inputs_stable'] for h in history),warnings_in_selected_logs=sum(len(re.findall(r': warning:',Path(receipts[Path(a['receipt'])]['log_path']).read_text())) for a in accepted),no_dependency_rebuild=True)
 result['claims']={'CP1_open_regular_neighbourhood':'PASS','CP2_actual_ContMDiffVectorBundle_infinity':'PASS','raw_same_map_consumer':'PASS','CP3_smooth_actual_nativeQuotient':'PASS','actual_local_smooth_normal_lifts_and_literal_quotient_coordinates':'PASS','smooth_global_normal_frame_and_thickening':'NOT_CLAIMED','prescribed_boundary_embedded_DET_moves_Poincare':'NOT_CLAIMED'}
 result['runner_timeout_reports']=1
 result['gate_receipt']=amap['AuditSmoothNormalBundle']['receipt']
 attempt.write_text(json.dumps(result,indent=2)+'\n');(r/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
 residual=['Smooth approximation of separately produced global continuous native normal sections, with quantitative preservation of independence; global linear triviality/continuous lifting/free framing are separately owned and not duplicated here.','A genuine smooth immersed normal thickening of the same disk remains a future consumer.','Prescribed Whitney boundary/corner framing, embedded Whitney/DET, moves and full Poincare remain separate and unclaimed.']
 report=f'''# Actual smooth normal quotient bundle

**PASS: frozen CP1+CP2 raw target, optional CP3 raw target, local smooth native normal lifts; ALL{count} std3/safety.**

`regularRoom_of_native_rank` produces an open Omega containing the original compact S, with the SAME native derivative injective and d(Omega) native interior. It unions the already-proved actual source charts' rank/interior balls; no open room or atlas is raw input. Compactness is not needed by this stronger room lemma. The smooth base is the genuine open subtype of Complex with its inherited manifold structure. No smooth structure is assigned to arbitrary compact/fractal S.

`ambientNormalChange_contMDiffAt` proves smoothness of the normal block of the derivative of the actual ambient chart overlap `F.chart ∘ C.chart.symm`; `ambientNormalChange_eq` identifies it with the supplier's actual `snd(F⁻¹(E(0,a)))` change for the same native tangent column. `quotient_contMDiffVectorBundle` installs the genuine Mathlib `ContMDiffVectorBundle ∞ Complex ... IPlane` mixin on the PRECEDING canonical coinduced quotient topology and its actual derivative-coordinate FiberBundle/VectorBundle classes. There is no arbitrary basis/product topology or assumption that native unbundled E4 coordinates vary smoothly. No Boundaryless native X is introduced.

The frozen raw target is `actualSmoothNormalQuotientTarget_holds`; the expanded original-map consumer is `exact_raw_smooth_normal_quotient_consumer`, both in `source/SmoothNormalConsumers.lean` (receipt `SmoothNormalConsumers-002`). It returns the produced open regular room, actual charts, C-infinity mixin, and continuous OPEN original nativeQuotient.

CP1+CP2 compiled BEFORE CP3 was started. `nativeLift_contMDiff` proves smoothness of the actual tangent-pullback lift in its genuine pullback charts. `nativeQuotient_contMDiff` then uses the actual native chart tangent map and normal projection in the quotient atlas. `actualSmoothNativeQuotientTarget_holds` discharges the CP3 raw compact-source inputs internally. `localNormalLift_contMDiffOn` gives joint smooth native tangent representatives in original source/normal coordinates; `localNormalLift_quotient_coordinates` identifies their literal quotient classes with inverse normal coordinates. These are local lifts, not a global frame.

The general Mathlib `Geometry/Manifold/VectorBundle/Pullback.olean` is unavailable in this environment; the failed import receipt is preserved. `nativeSmoothVectorBundle` specializes that source's short coordinate-change proof to this actual native pullback, rather than rebuilding libraries or adding a smooth-pullback conclusion as an input.

Checkpoints: `CHECKPOINT01.json` ALL47; `CHECKPOINT02.json` ALL59; `CHECKPOINT03.json` ALL{count}. Each has immutable source/object/log/receipt/environment/wrapper captures. Final gate: `{Path(result['gate_receipt']).name}`. Exact current bindings and supplier pins are in `VERIFICATION.json` and `SUPPLIER_PINS.json`, with final `MANIFEST.json`. The two targets are independently frozen in `TARGET_FREEZE.json` and `CP3_TARGET_FREEZE.json`.

Compiler: `{v.stdout.strip()}`. All {len(history)} Lean attempts are preserved, including {result['failed_lean_attempts']} failures, {result['watchdog_failures']} watchdog kills and {result['unstable_input_attempts']} unstable-input attempts. Bounded official435 wrapper: 240 seconds, 5 GiB RSS, wrapper maximum 8M heartbeats with stricter local limits on proof modules. The final gate checks every owned declaration, including {result['generated_internal_declarations']} generated/internal and {result['private_declarations']} private declarations, for standard-three axioms and no axiom/unsafe/partial/implementedBy bypasses. Audit/Probe are administrative harnesses. Selected logs have {result['warnings_in_selected_logs']} warnings. A separate outer-run RETURNED_timeout at 03:58:24 UTC is preserved in `evidence/runner-timeout.json` and `evidence/CONTINUATION.md`; it is not miscounted as a Lean self-watchdog kill. The same-scope ten-minute continuation inspected the actual failed receipt006, completed the lift proof, then ran final gates and administrative sealing. No Git, dispatch, push, foreign write, dependency rebuild or whole-library census was used. Predecessor source/receipt bytes remain unchanged. The inherited historical quotient-algebra receipts' original-object-hash limitation remains explicit in the supplier chain; current consumed bytes are pinned and axiom closure checked.

## Honest remaining DAG

1. Smooth the separately produced global continuous native normal sections while preserving independence. This packet does not duplicate root/C4 global linear triviality, continuous section lifting or free framing.
2. Construct a genuine smooth immersed normal thickening of the same disk.
3. Address prescribed Whitney boundary/corner framing, embedded Whitney/DET, moves and full topological Poincare separately.

No missing input remains for the exact smooth-bundle and smooth-quotient targets proved here. No global smooth frame, prescribed boundary extension, embedded disk or full theorem is claimed.
'''
 (r/'REPORT.md').write_text(report)
 files=[{'path':str(p.relative_to(r)),'sha256':sha(p),'size':p.stat().st_size} for p in sorted(r.rglob('*')) if p.is_file() and p.name!='MANIFEST.json']
 (r/'MANIFEST.json').write_text(json.dumps({'scope':str(r),'contract':'50661b92d9c203f18a4da75b3f2ac60af5aae2e6','status':result['status'],'sealed_at':now(),'gate_count':count,'files':files,'residual':residual},indent=2)+'\n')
 print(json.dumps(result,indent=2));print('MANIFEST_SHA256',sha(r/'MANIFEST.json'))
except Exception as exc:
 result.update(status='FAIL_NOT_SEALED',error=repr(exc),traceback=traceback.format_exc(),finished_at=now());attempt.write_text(json.dumps(result,indent=2)+'\n');print(result['traceback']);raise
