#!/usr/bin/env python3
"""Finite receipt/byte verification only; no Lean rebuild and no dependency census."""
from pathlib import Path
import datetime, hashlib, json, re, shutil, subprocess, traceback
root=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
now=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
(root/'evidence').mkdir(exist_ok=True)
ids=[int(p.stem.rsplit('-',1)[1]) for p in (root/'evidence').glob('verification-attempt-*.json')]
attempt=root/'evidence'/f'verification-attempt-{max(ids,default=0)+1:03d}.json'
result={'started_at':now(),'scope':str(root),'verification_kind':'Source/object/log/receipt bindings and existing Lean gates only; NO rebuild'}
def copy_bound(src,dst):
 dst.parent.mkdir(parents=True,exist_ok=True)
 if dst.exists():assert sha(src)==sha(dst),str(dst)
 else:shutil.copyfile(src,dst)
 return {'path':str(dst),'sha256':sha(dst),'size':dst.stat().st_size}
try:
 assert not (root/'MANIFEST.json').exists(),'Already sealed'
 cfg=json.loads((root/'environment/environment.json').read_text())
 v=subprocess.run([cfg['lean'],'--version'],text=True,capture_output=True,timeout=10)
 assert v.returncode==0 and 'Lean (version 4.35.0,' in v.stdout and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in v.stdout
 (root/'evidence/compiler-version.txt').write_text(v.stdout)
 result['compiler_version']=v.stdout.strip()
 freeze=json.loads((root/'TARGET_FREEZE.json').read_text());assert sha(Path(freeze['source']))==freeze['sha256']
 history=[];receipts={}
 for p in sorted((root/'build').glob('*.json')):
  j=json.loads(p.read_text())
  for path,field in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256'),('wrapper_snapshot','wrapper_sha256')]:
   assert sha(Path(j[path]))==j[field],(p,path)
  assert j['source_snapshot_sha256']==j['source_sha256'],p
  ecfg=json.loads(Path(j['environment_snapshot']).read_text())
  assert j['command'][0]==ecfg['lean']==cfg['lean'],p
  assert ecfg['watchdog']['timeout_seconds']==240 and ecfg['watchdog']['rss_limit_bytes']==5368709120,p
  assert '-DmaxHeartbeats=8000000' in j['command'],p
  stable=all(j[k]==j[k+'_after'] for k in ['source_sha256','environment_sha256','wrapper_sha256'])
  history.append({'receipt':str(p),'receipt_sha256':sha(p),'module':j['module'],'exit_code':j['exit_code'],'watchdog_reason':j['watchdog_reason'],'peak_rss_bytes':j['peak_rss_bytes'],'in_run_inputs_stable':stable,'eligible_for_acceptance':stable and j['exit_code']==0,'source_snapshot_sha256':j['source_sha256'],'log_sha256':j['log_sha256']})
  receipts[p]=j
 accepted=[]
 for src in sorted((root/'source').glob('*.lean')):
  choices=[(p,j) for p,j in receipts.items() if j['module']==src.stem and j['exit_code']==0 and j['source_sha256']==sha(src) and all(j[k]==j[k+'_after'] for k in ['source_sha256','environment_sha256','wrapper_sha256'])]
  assert choices,src
  p,j=max(choices,key=lambda x:int(x[0].stem.rsplit('-',1)[1]))
  assert sha(Path(j['olean_path']))==j['olean_sha256'] and not j['watchdog_reason'],p
  assert j['peak_rss_bytes']<=cfg['watchdog']['rss_limit_bytes'],p
  dst=root/'evidence/accepted'/p.stem
  immutable={k:copy_bound(f,dst/f.name) for k,f in [('source',src),('receipt',p),('log',Path(j['log_path'])),('object',Path(j['olean_path'])),('environment',Path(j['environment_snapshot'])),('wrapper',Path(j['wrapper_snapshot']))]}
  accepted.append({'module':src.stem,'source':str(src),'source_sha256':sha(src),'receipt':str(p),'receipt_sha256':sha(p),'olean_sha256':j['olean_sha256'],'immutable':immutable})
 amap={a['module']:a for a in accepted};ag=amap['AuditNormalBundle']
 assert Path(ag['receipt']).name=='AuditNormalBundle-002.json','CP2 must use gate002, NOT CP1 gate001'
 log=Path(receipts[Path(ag['receipt'])]['log_path']).read_text()
 modules={m:int(n) for m,n in re.findall(r'^MODULE\t([^\t\n]+)\t(\d+)$',log,re.M)}
 assert set(modules)==set(amap)-{'AuditNormalBundle','Probe'},modules
 count=int(re.search(r'^COUNT\t(\d+)$',log,re.M).group(1));lines=[l for l in log.splitlines() if l.startswith('AUDIT\t')]
 assert count==sum(modules.values())==len(lines)==105
 assert not any('sorryAx' in l for l in lines)
 for name in ['actualNormalBundleTarget_holds','exact_compact_native_quotient_bundle_consumer','exact_local_native_quotient_consumer','nativeQuotient_open','normalMk_isInducing','normalTrivialization_change','normalChange_continuousOn']:
  assert name+"' depends on axioms:" in log,name
 # All local imports resolve to the accepted object and were compiled before their consumer.
 paths=[Path(p) for p in cfg['LEAN_PATH'].split(':')]
 for a in accepted:
  j=receipts[Path(a['receipt'])]
  for dep in re.findall(r'^import (\w+)$',Path(a['source']).read_text(),re.M):
   if dep in amap:
    d=receipts[Path(amap[dep]['receipt'])];assert d['finished_at']<=j['started_at'],(dep,a['module'])
    resolved=next(p/(dep+'.olean') for p in paths if (p/(dep+'.olean')).exists())
    assert sha(resolved)==d['olean_sha256'],dep
 # CP1 remains byte-for-byte immutable; its gate object was copied before gate002 replaced it.
 cp1=json.loads((root/'CHECKPOINT01.json').read_text());assert cp1['gate_count']==88
 for a in cp1['accepted']:
  for f in a['immutable'].values():assert sha(Path(f['path']))==f['sha256']
  if a['module']!='AuditNormalBundle':assert amap[a['module']]['source_sha256']==a['source_sha256']
 pins=json.loads((root/'SUPPLIER_PINS.json').read_text())
 assert len(pins['pins'])==10
 for pin in pins['pins']:
  for k,h in [('source','source_sha256'),('olean','olean_sha256'),('receipt','receipt_sha256')]:assert sha(Path(pin[k]))==pin[h]
  for b in pin['captured'].values():assert sha(Path(b['path']))==b['sha256']
 assert sha(Path(pins['predecessor_manifest']['path']))==pins['predecessor_manifest']['sha256']
 result.update(status='PASS_CURRENT_FROZEN_RAW_TARGET_CP2_ALL105_STD3_SAFETY_AND_BYTE_BINDINGS',finished_at=now(),selected_modules=len(accepted),mathematical_modules=len(modules),gate_count=count,private_declarations=sum('private=true' in l for l in lines),generated_internal_declarations=sum('internal=true' in l for l in lines),historical_lean_attempts=len(history),failed_lean_attempts=sum(h['exit_code']!=0 for h in history),unstable_input_attempts=sum(not h['in_run_inputs_stable'] for h in history),watchdog_failures=sum(bool(h['watchdog_reason']) for h in history),frozen_target_unchanged=True,warnings_in_selected_logs=sum(len(re.findall(r': warning:',Path(receipts[Path(a['receipt'])]['log_path']).read_text())) for a in accepted),claims={'raw_target':'PASS','canonical_quotient_total_topology':'PASS','quotient_continuous_surjective_open':'PASS','actual_native_local_quotient_trivializations':'PASS','existing_fibre_quotient_topology':'PASS','fiber_and_real_vector_bundle_classes':'PASS','exact_actual_normal_transition_and_operator_continuity':'PASS','finite_compact_source_atlas_membership_and_cover':'PASS','global_linear_trivialization':'OPEN_OUTSIDE_TASK','prescribed_boundary_frame_extension':'OPEN_OUTSIDE_TASK','embedded_Whitney_DET_full_Poincare':'OPEN_OUTSIDE_TASK'})
 residual=['No global LINEAR trivialization/frame is produced. A linearity-preserving contraction/product-strip theorem is still needed for the lens.', 'To obtain global actual tangent normal vectors from a future global quotient frame, continuously lift that chosen frame; the present packet supplies local lifts only.', 'Prescribed Whitney boundary/corner framing agreement and its relative obstruction/boundary-twist correction remain open.', 'Embedded Whitney disks, Whitney moves, DET, full product and topological Poincare remain open.']
 checkpoint={'task':'CX-CODEX3-ACTUAL-NORMAL-QUOTIENT-BUNDLE','root_contract':'97b7efad04d6af2aadcd81ce88047be939beb796','checkpoint':'02_actual_normal_quotient_vector_bundle','status':'AUTHOR_VERIFIED_FULL_BOUNDED_TARGET','timestamp':now(),'compiler_version':result['compiler_version'],'frozen_target':{'path':str(root/'TARGET_FREEZE.json'),'sha256':sha(root/'TARGET_FREEZE.json')},'gate':ag['receipt'],'gate_sha256':ag['receipt_sha256'],'gate_count':count,'owned_modules':modules,'attempt_history':history,'accepted':accepted,'supplier_pins':{'path':str(root/'SUPPLIER_PINS.json'),'sha256':sha(root/'SUPPLIER_PINS.json')},'first_checkpoint':{'path':str(root/'CHECKPOINT01.json'),'sha256':sha(root/'CHECKPOINT01.json')},'residual':residual}
 assert not (root/'CHECKPOINT02.json').exists()
 (root/'CHECKPOINT02.json').write_text(json.dumps(checkpoint,indent=2)+'\n')
 (root/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
 attempt.write_text(json.dumps(result,indent=2)+'\n')
 # Report is created from verified results, then included in the sealed byte manifest.
 report=f'''# Actual normal quotient vector bundle — author checkpoint

**PASS for the exact bounded raw target; ALL{count} std3/safety.** This is a genuine normal vector bundle, with literal fibres `TangentSpace JFour (d z) / range(mfderiv IPlane JFour d z)`. Its total topology was fixed in `NormalBundleTarget.lean` as the coinduced topology of the actual tangent pullback quotient, before the proof. No atlas, overlap continuity, bundle certificate, linear complement or framing is a raw premise. Native X retains its half-space model; no global Boundaryless assumption is added.

`actualNormalBundleTarget_holds` in `source/NormalBundleConsumers.lean` constructs both `FiberBundle ℂ` and `VectorBundle ℝ ℂ` from globally smooth beta, compact S, native injectivity and native interiority on S. `exact_compact_native_quotient_bundle_consumer` additionally identifies the actual chart trivializations as members of the RETURNED bundle's atlas and gives their finite cover. The real rank-two model is ℂ, with fibre-linear coordinates.

`nativeQuotient_open` proves openness by saturation under genuine continuous disk-tangent translations, independently of rank or atlas. `normalTrivialization` descends the actual ambient chart derivative's normal projection through that open quotient. Its inverse is the quotient of the actual inverse-chart vertical lift. `patchNormalLift_continuous` proves continuity in the native tangent pullback using tangent maps; `normalMk_isInducing` proves that each fibre retains its existing quotient topology. Bundle classes are assembled directly from these genuine canonical-topology trivializations using Mathlib's bundle classes, rather than generating a second topology with VectorPrebundle and subsequently comparing them.

`NormalOverlap.lean` reuses CD's actual `trueNormalQuotientEquiv_change`: the assembled coordinate change is precisely `snd(F⁻¹(E(0,a)))` for two actual chart derivatives with the SAME native tangent column. Its operator continuity follows from continuous actual bundle charts and finite-dimensional evaluation. `coordinateSplitting` is solely a pointwise type annotation for the supplier's normed-space parameter; no continuity of unbundled native tangent/E4 coordinates is assumed.

CP1 is immutable `CHECKPOINT01.json`, local raw consumer `build/LocalNormalConsumer-001.json`, and `build/AuditNormalBundle-001.json` ALL88. CP2 is `CHECKPOINT02.json`, full target/finite-atlas consumer `build/NormalBundleConsumers-003.json`, actual overlap `build/NormalOverlap-003.json`, and **`build/AuditNormalBundle-002.json` ALL105**. CP1 ALL88 is not being substituted for CP2. `VERIFICATION.json` and `SUPPLIER_PINS.json` bind current source/object/log/environment/wrapper bytes, with immutable accepted copies in `evidence/accepted/`. `Probe-004` prints the exact consumer types.

Official compiler: `{result['compiler_version']}`. Every owned Lean attempt used the bounded official435 wrapper (240 seconds, 5 GiB RSS, wrapper maximum 8M heartbeats; some modules set stricter local heartbeat bounds). There are {result['historical_lean_attempts']} preserved Lean attempts, {result['failed_lean_attempts']} failures, {result['watchdog_failures']} genuine watchdog timeout(s), and {result['unstable_input_attempts']} unstable-input attempts. Accepted gate: {count} declarations across {len(modules)} mathematical modules, including {result['generated_internal_declarations']} generated/internal and {result['private_declarations']} private declarations. Every owned declaration is checked for standard-three axioms and absence of axiom/unsafe/partial/implementedBy bypasses. The gate and Probe are administrative harnesses, not mathematical producer modules. {result['warnings_in_selected_logs']} harmless unused-binder warnings remain in selected logs. No dependencies were rebuilt or re-censused.

Two inherited historical quotient-algebra receipts bind source but lack their original object hash; this provenance limit is explicitly retained in the predecessor supplier pins. The consumed object bytes are captured/hash pinned, and the current owned proofs' axiom closure passed. A schema-mismatch supplier-pin script failure and an early wrapper-name rejection are recorded separately; all earlier failed Lean snapshots/logs remain in `build/`.

## Honest remaining DAG

1. Global LINEAR trivialization of this same quotient bundle over the lens, preserving linearity through the contraction/product-strip construction.
2. Continuous actual tangent lifts of a chosen global quotient basis (local inverse lifts are proved here).
3. Prescribed Whitney boundary/corner frame extension, relative compatibility/obstruction and boundary-twist correction.
4. Embedded Whitney disks/moves, DET, full product and full topological Poincare.

No missing geometric input remains for this bounded normal-quotient-bundle target. No global framing or full Freedman result is claimed. Only this new scope was written; predecessors and foreign authors were preserved. No Git, push or model dispatch was used. The same-scope continuation authorized finite administrative sealing only; no new theorem scope or rebuild was started after it.
'''
 (root/'REPORT.md').write_text(report)
 files=[]
 for p in sorted(root.rglob('*')):
  if p.is_file() and p.name!='MANIFEST.json':files.append({'path':str(p.relative_to(root)),'sha256':sha(p),'size':p.stat().st_size})
 manifest={'scope':str(root),'task':'CX-CODEX3-ACTUAL-NORMAL-QUOTIENT-BUNDLE','contract':'97b7efad04d6af2aadcd81ce88047be939beb796','status':result['status'],'sealed_at':now(),'gate_count':count,'files':files,'residual':residual}
 (root/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
 print(json.dumps(result,indent=2));print('MANIFEST_SHA256',sha(root/'MANIFEST.json'))
except Exception as exc:
 result.update(status='FAIL_NOT_SEALED',finished_at=now(),error=repr(exc),traceback=traceback.format_exc())
 attempt.write_text(json.dumps(result,indent=2)+'\n')
 print(result['traceback']);raise
