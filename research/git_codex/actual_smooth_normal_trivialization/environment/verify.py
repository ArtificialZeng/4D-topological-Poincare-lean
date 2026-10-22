#!/usr/bin/env python3
"""Bounded receipt/byte verification of this scope; no Lean rebuilds."""
from pathlib import Path
import datetime,hashlib,json,re,shutil,subprocess,traceback
r=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
now=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
ids=[int(p.stem.rsplit('-',1)[1]) for p in (r/'evidence').glob('verification-attempt-*.json')]
attempt=r/'evidence'/f'verification-attempt-{max(ids,default=0)+1:03d}.json'
result={'task':'CX-CODEX3-ACTUAL-SMOOTH-NORMAL-TRIVIALIZATION','started_at':now(),'scope':str(r)}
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
 f=json.loads((r/'TARGET_ACCEPTED_FREEZE.json').read_text());assert sha(Path(f['target']))==f['sha256']
 for freeze,snapshot in [('TARGET_FREEZE.json','frozen.Target.lean.txt'),('TARGET_FINAL_FREEZE.json','final.Target.lean.txt'),('TARGET_ACCEPTED_FREEZE.json','accepted.Target.lean.txt')]:
  j=json.loads((r/freeze).read_text());assert sha(r/'evidence'/snapshot)==j['sha256']
 j=json.loads((r/'TARGET_FREEZE.json').read_text());assert sha(r/'evidence/TASK.md')==j['task_sha256']
 receipts={};history=[]
 for p in sorted((r/'build').glob('*.json')):
  j=json.loads(p.read_text())
  for k,h in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256'),('wrapper_snapshot','wrapper_sha256')]:assert sha(Path(j[k]))==j[h],(p,k)
  assert j['source_snapshot_sha256']==j['source_sha256']
  c=json.loads(Path(j['environment_snapshot']).read_text());assert c['lean']==j['command'][0]==cfg['lean']
  assert c['watchdog']['timeout_seconds']==240 and c['watchdog']['rss_limit_bytes']==5368709120
  assert '-DmaxHeartbeats=8000000' in j['command']
  stable=all(j[k]==j[k+'_after'] for k in ['source_sha256','environment_sha256','wrapper_sha256'])
  history.append({'receipt':str(p),'sha256':sha(p),'module':j['module'],'exit_code':j['exit_code'],'watchdog_reason':j['watchdog_reason'],'in_run_inputs_stable':stable,'peak_rss_bytes':j['peak_rss_bytes']})
  receipts[p]=j
 accepted=[]
 for src in sorted((r/'source').glob('*.lean')):
  choices=[(p,j) for p,j in receipts.items() if j['module']==src.stem and j['exit_code']==0 and j['source_sha256']==sha(src) and all(j[k]==j[k+'_after'] for k in ['source_sha256','environment_sha256','wrapper_sha256'])]
  assert choices,('No passing current-source receipt',src)
  p,j=max(choices,key=lambda a:int(a[0].stem.rsplit('-',1)[1]));assert sha(Path(j['olean_path']))==j['olean_sha256']
  assert not j['watchdog_reason'] and j['peak_rss_bytes']<=cfg['watchdog']['rss_limit_bytes']
  assert not re.search(r': warning:',Path(j['log_path']).read_text()),('Selected warnings',p)
  dst=r/'evidence/accepted'/p.stem
  bound={k:capture(f,dst/f.name) for k,f in [('source',src),('receipt',p),('log',Path(j['log_path'])),('object',Path(j['olean_path'])),('environment',Path(j['environment_snapshot'])),('wrapper',Path(j['wrapper_snapshot']))]}
  accepted.append({'module':src.stem,'source':str(src),'source_sha256':sha(src),'receipt':str(p),'receipt_sha256':sha(p),'olean_sha256':j['olean_sha256'],'immutable':bound})
 amap={a['module']:a for a in accepted};a=amap['AuditSmoothCoordinates'];j=receipts[Path(a['receipt'])]
 log=Path(j['log_path']).read_text();mods={m:int(n) for m,n in re.findall(r'^MODULE\t([^\t\n]+)\t(\d+)$',log,re.M)}
 lines=[l for l in log.splitlines() if l.startswith('AUDIT\t')];count=int(re.search(r'^COUNT\t(\d+)$',log,re.M).group(1))
 assert set(mods)==set(amap)-{'AuditSmoothCoordinates','Probe'}
 assert count==len(lines)==sum(mods.values()) and not any('sorryAx' in l for l in lines)
 for name in ['actualSmoothNormalCoordinatesTarget_holds','exact_raw_global_smooth_trivialization_consumer','actualPrescribedNormalCompletionTarget_holds','exact_raw_prescribed_normal_completion_consumer','originalCoefficient_contMDiffAt','rotatedNative_contMDiffAt']:
  assert name+"' depends on axioms:" in log,name
 paths=[Path(p) for p in cfg['LEAN_PATH'].split(':')]
 for a in accepted:
  j=receipts[Path(a['receipt'])]
  for dep in re.findall(r'^import (\w+)$',Path(a['source']).read_text(),re.M):
   if dep in amap:
    dj=receipts[Path(amap[dep]['receipt'])];assert dj['finished_at']<=j['started_at'],(dep,a['module'])
    obj=next(p/(dep+'.olean') for p in paths if (p/(dep+'.olean')).exists());assert sha(obj)==dj['olean_sha256']
 for name,n in [('CHECKPOINT01.json',80),('CHECKPOINT02.json',count)]:
  cp=json.loads((r/name).read_text());assert cp['gate_count']==n
  for a in cp['accepted']:
   for f in a['immutable'].values():assert sha(Path(f['path']))==f['sha256']
   if a['module']!='AuditSmoothCoordinates':assert amap[a['module']]['source_sha256']==a['source_sha256']
 pins=json.loads((r/'SUPPLIER_PINS.json').read_text());assert len(pins['pins'])==9
 for pin in pins['pins']:
  for k,h in [('source','source_sha256'),('object','object_sha256'),('receipt','receipt_sha256')]:assert sha(Path(pin[k]))==pin[h]
  j=json.loads(Path(pin['receipt']).read_text());assert j['exit_code']==0 and j['source_sha256']==pin['source_sha256'] and j['olean_sha256']==pin['object_sha256']
  for f in pin['captured'].values():assert sha(Path(f['path']))==f['sha256']
  obj=next(p/(pin['module']+'.olean') for p in paths if (p/(pin['module']+'.olean')).exists());assert sha(obj)==pin['object_sha256']
 for f in pins['supplier_manifests']:assert sha(Path(f['path']))==f['sha256']
 interface=json.loads((r/'CP1_INTERFACE.json').read_text());assert sha(Path(interface['checkpoint']))==interface['checkpoint_sha256']
 result.update(status='PASS_CP1_SMOOTH_GLOBAL_TRIVIALIZATION_CP2_PRESCRIBED_NATIVE_COMPLETION_ALL_OWNED_STD3_SAFETY',finished_at=now(),compiler_version=v.stdout.strip(),mathematical_modules=len(mods),selected_modules=len(accepted),gate_count=count,private_declarations=sum('private=true' in l for l in lines),generated_internal_declarations=sum('internal=true' in l for l in lines),historical_lean_attempts=len(history),failed_lean_attempts=sum(h['exit_code']!=0 for h in history),watchdog_failures=sum(bool(h['watchdog_reason']) for h in history),unstable_input_attempts=sum(not h['in_run_inputs_stable'] for h in history),warnings_in_selected_logs=0,no_dependency_rebuild=True,gate_receipt=amap['AuditSmoothCoordinates']['receipt'],accepted=accepted,attempts=history)
 result['claims']={'CP1_canonical_actual_smooth_global_linear_coordinates':'PASS','CP1_actual_global_Trivialization_univ_forward_inverse_smooth':'PASS','CP2_same_original_u_and_actual_smooth_w':'PASS','CP2_literal_quotient_basis_everywhere_on_open_room':'PASS','CP2_original_native_u_existence':'EXPLICIT_PREMISE_NOT_PRODUCED','canonical_Whitney_sigma_zero_obstruction_relative_second_frame':'NOT_CLAIMED','global_normal_thickening_embedded_DET_cancellation_product_Poincare':'SEPARATELY_OWNED_OR_OPEN_NOT_CLAIMED'}
 attempt.write_text(json.dumps(result,indent=2)+'\n');(r/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
 residual=['Existence of the prescribed smooth native u with nonzero quotient remains a genuine explicit input; C1 supplies it conditionally from a nonzero continuous quotient section and matching independent prescribed boundary lift. Canonical Whitney sigma and zero obstruction are not proved.','Root CD actual_open_edge_whitney_class and C1 actual_corner_collar_germs own prescribed boundary geometry; C4 owns global native normal thickening. Prescribed second-vector framing and boundary twists remain separate.','Embedded Whitney/DET, cancellation and proper-product assembly, and full topological Poincare remain unclaimed.']
 files=[{'path':str(p.relative_to(r)),'sha256':sha(p),'size':p.stat().st_size} for p in sorted(r.rglob('*')) if p.is_file() and p.name!='MANIFEST.json']
 (r/'MANIFEST.json').write_text(json.dumps({'task':result['task'],'scope':str(r),'contract_sha256':json.loads((r/'TARGET_FREEZE.json').read_text())['task_sha256'],'status':result['status'],'sealed_at':now(),'gate_count':count,'files':files,'residual':residual},indent=2)+'\n')
 print(json.dumps({k:v for k,v in result.items() if k not in ['accepted','attempts']},indent=2));print('MANIFEST_SHA256',sha(r/'MANIFEST.json'))
except Exception as exc:
 result.update(status='FAIL_NOT_SEALED',error=repr(exc),traceback=traceback.format_exc(),finished_at=now());attempt.write_text(json.dumps(result,indent=2)+'\n');print(result['traceback']);raise
