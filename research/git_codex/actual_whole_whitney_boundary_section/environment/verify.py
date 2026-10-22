#!/usr/bin/env python3
"""Bounded receipt/byte verification of this scope; no Lean rebuilds."""
from pathlib import Path
import datetime,hashlib,json,re,shutil,subprocess,traceback
r=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
now=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
ids=[int(p.stem.rsplit('-',1)[1]) for p in (r/'evidence').glob('verification-attempt-*.json') if re.fullmatch(r'verification-attempt-\d+\.json',p.name)]
attempt=r/'evidence'/f'verification-attempt-{max(ids,default=0)+1:03d}.json'
result={'task':'CX-CODEX3-ACTUAL-WHOLE-WHITNEY-BOUNDARY-SECTION','started_at':now(),'scope':str(r)}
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
 f=json.loads((r/'TARGET_FREEZE.json').read_text());assert sha(Path(f['target']))==f['sha256']
 j=json.loads((r/'TARGET_FREEZE.json').read_text());assert sha(r/'evidence/frozen.Target.lean.txt')==j['sha256']
 assert sha(r/'evidence/TASK.md')==j['task_sha256'] and j['contract'].startswith('f78731f5d')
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
 amap={a['module']:a for a in accepted};a=amap['AuditWholeBoundary'];j=receipts[Path(a['receipt'])]
 log=Path(j['log_path']).read_text();mods={m:int(n) for m,n in re.findall(r'^MODULE\t([^\t\n]+)\t(\d+)$',log,re.M)}
 lines=[l for l in log.splitlines() if l.startswith('AUDIT\t')];count=int(re.search(r'^COUNT\t(\d+)$',log,re.M).group(1))
 assert set(mods)==set(amap)-{'AuditWholeBoundary','Probe'}
 assert count==len(lines)==sum(mods.values()) and not any('sorryAx' in l for l in lines)
 for name in ['actualWholeBoundarySectionTarget_holds', 'compatible_single_sign', 'endpointCompatibility_iff_single_sign', 'actual_two_lower_positive_blends', 'beta_canonical_lower_ne_zero', 'beta_four_corner_blends', 'endpointCompatibility_iff_forward_product', 'native_linear_combination_continuous', 'native_frontier_quotient_continuous', 'pasteFrontierCurves_continuous', 'zeroCornerNative_continuous', 'oneCornerNative_continuous', 'zero_corner_native_limit', 'one_corner_native_limit', 'beta_upper_normal_ne_zero', 'beta_zero_upper_blend', 'beta_one_upper_blend', 'expanded_original_boundary_transition_consumer', 'edgeCurve_continuous', 'actual_corner_column_one_ne_zero', 'beta_zero_vertex_nonzero', 'beta_one_vertex_nonzero', 'actual_edge_curves_nonzero', 'frontierNativeCurve_continuous', 'same_beta_whole_section_consumer', 'original_actual_whole_boundary_section']:
  assert name+"' depends on axioms:" in log,name

 paths=[Path(p) for p in cfg['LEAN_PATH'].split(':')]
 for a in accepted:
  j=receipts[Path(a['receipt'])]
  for dep in re.findall(r'^import (\w+)$',Path(a['source']).read_text(),re.M):
   if dep in amap:
    dj=receipts[Path(amap[dep]['receipt'])];assert dj['finished_at']<=j['started_at'],(dep,a['module'])
    obj=next(p/(dep+'.olean') for p in paths if (p/(dep+'.olean')).exists());assert sha(obj)==dj['olean_sha256']
 for name,n in [('CHECKPOINT01.json',60),('CHECKPOINT02.json',count)]:
  cp=json.loads((r/name).read_text());assert cp['gate_count']==n
  for a in cp['accepted']:
   for f in a['immutable'].values():assert sha(Path(f['path']))==f['sha256']
   if a['module']!='AuditWholeBoundary':assert amap[a['module']]['source_sha256']==a['source_sha256']
 pins=json.loads((r/'SUPPLIER_PINS.json').read_text());assert len(pins['api'])==13
 for pin in pins['api']:
  for k,h in [('source','source_sha256'),('object','object_sha256'),('receipt','receipt_sha256')]:assert sha(Path(pin[k]))==pin[h]
  j=json.loads(Path(pin['receipt']).read_text());assert j['exit_code']==0 and j['source_sha256']==pin['source_sha256'] and j['olean_sha256']==pin['object_sha256']
  for f in pin['captured'].values():assert sha(Path(f['path']))==f['sha256']
  obj=next(p/(pin['module']+'.olean') for p in paths if (p/(pin['module']+'.olean')).exists());assert sha(obj)==pin['object_sha256']
 ref=json.loads((r/'READ_ONLY_REFERENCES.json').read_text());assert sha(Path(ref['source']))==ref['source_sha256'] and sha(Path(ref['captured_excerpt']))==ref['excerpt_sha256']
 authority=json.loads((r/'CONTINUATION_AUTHORITY.json').read_text());assert sha(Path(authority['path']))==authority['sha256'] and authority['frozen_target_sha256']==json.loads((r/'TARGET_FREEZE.json').read_text())['sha256']
 interface=json.loads((r/'CP1_INTERFACE.json').read_text());assert sha(Path(interface['checkpoint']))==interface['checkpoint_sha256']
 result.update(status='PASS_EXACT_FROZEN_WHOLE_BOUNDARY_SECTION_SAME_BETA_E_ALL_OWNED_STD3_SAFETY',finished_at=now(),compiler_version=v.stdout.strip(),mathematical_modules=len(mods),selected_modules=len(accepted),gate_count=count,private_declarations=sum('private=true' in l for l in lines),generated_internal_declarations=sum('internal=true' in l for l in lines),historical_lean_attempts=len(history),failed_lean_attempts=sum(h['exit_code']!=0 for h in history),watchdog_failures=sum(bool(h['watchdog_reason']) for h in history),unstable_input_attempts=sum(not h['in_run_inputs_stable'] for h in history),warnings_in_selected_logs=0,no_dependency_rebuild=True,gate_receipt=amap['AuditWholeBoundary']['receipt'],accepted=accepted,attempts=history)
 result['claims']={'explicit_actual_compatibility_iff_negative_forward_determinant_product':'PROVED','single_sign_uniform_at_both_original_corners':'PROVED_CONDITIONAL_ON_EXPLICIT_COMPATIBILITY','both_lower_positive_cone_blends_in_same_beta_quotient':'PROVED_CONDITIONAL_ON_EXPLICIT_COMPATIBILITY','both_upper_blends_in_same_beta_quotient':'PROVED','four_actual_corner_native_lifts_continuous_with_common_values_and_limits':'PROVED','native_linear_combinations_and_canonical_quotient_topology_descent':'PROVED','literal_lens_frontier_topological_pasting':'PROVED','expanded_original_A_D_consumer_retains_E_W_beta_and_e':'PROVED_WITH_REMAINING_SIGN_INPUT_VISIBLE','actualWholeBoundarySectionTarget_holds':'PROVED_EXACT_UNCHANGED_FROZEN_TARGET','same_E_ActualBoundarySection_producer':'PROVED_CANONICAL_QUOTIENT_SECTION_FROM_ACTUAL_NATIVE_FRONTIER_LIFT','original_oriented_intersection_sign_bridge':'OPEN','integer_obstruction_zero_extension_geometric_twist_DET_cancellation_product_Poincare':'NOT_CLAIMED'}
 assert 'theorem actualWholeBoundarySectionTarget_holds : actualWholeBoundarySectionTarget' in (r/'source/WholeBoundarySectionFinal.lean').read_text()
 assert 'actualWholeBoundarySectionTarget := '+ 'Poincare4D.ActualWholeWhitneyBoundarySection.actualWholeBoundarySectionTarget_holds' in (r/'source/AuditWholeBoundary.lean').read_text()
 result['incomplete_historical_audit_streams']=[str(p) for p,j in receipts.items() if j['module']=='AuditWholeBoundary' and j['exit_code']==0 and not re.search(r'^COUNT\t(\d+)$',Path(j['log_path']).read_text(),re.M)]
 cp2=json.loads((r/'CP2_INTERFACE.json').read_text());assert sha(Path(cp2['checkpoint']))==cp2['checkpoint_sha256']
 attempt.write_text(json.dumps(result,indent=2)+'\n');(r/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
 residual=['The original oriented opposite-intersection-sign pairing has not yet been identified with the actual forward-normal determinant compatibility. TubeArcData supplies transversality but not opposite signs; this exact remaining compatibility is visible in the original A/D consumer.', 'No value or vanishing of this prescribed section’s integer framing obstruction is proved. The prior actual integer-framing module can now be supplied this actual prescribed sigma, but extension still requires its winding to be zero.', 'Prescribed extension/geometric boundary twist, embedded Whitney/DET, cancellation, proper-product and original topological Poincare remain open and unclaimed.']

 files=[{'path':str(p.relative_to(r)),'sha256':sha(p),'size':p.stat().st_size} for p in sorted(r.rglob('*')) if p.is_file() and p.name!='MANIFEST.json']
 (r/'MANIFEST.json').write_text(json.dumps({'task':result['task'],'scope':str(r),'contract_sha256':json.loads((r/'TARGET_FREEZE.json').read_text())['task_sha256'],'status':result['status'],'sealed_at':now(),'gate_count':count,'files':files,'residual':residual},indent=2)+'\n')
 print(json.dumps({k:v for k,v in result.items() if k not in ['accepted','attempts']},indent=2));print('MANIFEST_SHA256',sha(r/'MANIFEST.json'))
except Exception as exc:
 result.update(status='FAIL_NOT_SEALED',error=repr(exc),traceback=traceback.format_exc(),finished_at=now());attempt.write_text(json.dumps(result,indent=2)+'\n');print(result['traceback']);raise
