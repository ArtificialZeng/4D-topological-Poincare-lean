#!/usr/bin/env python3
"""Verify exact author attempts, frozen chronology, all-owned gate and suppliers."""
import datetime,hashlib,json,pathlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
envp=root/'environment/environment.json';e=read(envp)
lean=pathlib.Path(e['lean'])
assert sha(lean)=='d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf'
version=subprocess.check_output([str(lean),'--version'],text=True).strip()
assert '4.35.0' in version and 'Release' in version
freeze=read(root/'TARGET_FREEZE.json');fr=pathlib.Path(freeze['target_receipt']);fd=read(fr)
assert fd['exit_code']==0 and sha(fr)==freeze['target_receipt_sha256']
assert sha(root/'source/CornerGermTarget.lean')==freeze['source_sha256']==fd['source_sha256']
success={};failures=[];attempts=[]
for p in sorted((root/'build').glob('*.json')):
 d=read(p)
 if 'command' not in d:continue
 m=d['module'];cmd=d['command'];assert cmd[0]==str(lean)
 assert '-DautoImplicit=false' in cmd and '-DmaxHeartbeats=8000000' in cmd
 assert d['source_sha256']==d['source_sha256_after']==sha(pathlib.Path(d['source_snapshot']))==d['source_snapshot_sha256']
 assert sha(pathlib.Path(d['log_path']))==d['log_sha256']
 assert pathlib.Path(d['environment'])==envp and sha(envp)==d['environment_sha256']
 assert pathlib.Path(cmd[4])==root/'source'/(m+'.lean') and pathlib.Path(cmd[-1])==root/'objects'/(m+'.olean')
 if m!='CornerGermTarget':assert d['started_at']>fd['finished_at'] and d['started_at']>freeze['frozen_at']
 attempts.append(str(p))
 if d['exit_code']:
  failures.append(str(p));continue
 source=root/'source'/(m+'.lean')
 if sha(source)==d['source_sha256']:
  assert sha(pathlib.Path(d['olean_path']))==d['olean_sha256']
  success[m]={'receipt':str(p),'receipt_sha256':sha(p),'source_sha256':d['source_sha256'],'olean_sha256':d['olean_sha256']}
modules={p.stem for p in (root/'source').glob('*.lean')}
assert modules==set(success) and len(modules)==6
ar=read(pathlib.Path(success['AuditCornerGerms']['receipt']));log=pathlib.Path(ar['log_path']).read_text()
counts={m:int(n) for m,n in re.findall(r'^MODULE\t([^\t]+)\t(\d+)$',log,re.M)}
assert set(counts)==modules and all(counts.values())
total=int(re.search(r'^COUNT\t(\d+)$',log,re.M).group(1));assert total==sum(counts.values())
records=[line.split('\t') for line in log.splitlines() if line.startswith(('AUDIT\t','AUDIT_CURRENT\t'))]
assert len(records)==total
private=sum(line[-3]=='true' for line in records);internal=sum(line[-2]=='true' for line in records)
expected=['Poincare4D.ActualCornerCollarGerms.'+n for n in ['exact_raw_corner_target','expanded_original_corner_consumer','four_native_derivative_consumer','actual_corner_source_nonvacuity']]
for name in expected:assert any(name in line for line in records),name
for marker in ['CORNER_GERMS_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS',
 'CORNER_GERMS_EXACT_RAW_EXPANDED_NATIVE_DERIVATIVE_AND_SOURCE_POINT_CONSUMERS_PASS']:assert marker in log
bindingp=root/'environment/supplier_bindings.json';bindings=read(bindingp);bound=0;limits=[];legacy_current_logs=[]
for s in bindings['suppliers']:
 source=pathlib.Path(s['source']);obj=pathlib.Path(s['object'])
 assert sha(source)==s['source_sha256'] and sha(obj)==s['object_sha256']
 rel=pathlib.Path(*s['module'].split('.')).with_suffix('.olean')
 selected=next(pathlib.Path(p)/rel for p in e['LEAN_PATH'].split(':') if (pathlib.Path(p)/rel).is_file())
 assert selected.resolve()==obj.resolve(),(selected,obj)
 matches=s.get('matching_actual_success_receipts',[])
 if matches:bound+=1
 else:limits.append(s['module'])
 for match in matches:
  p=pathlib.Path(match['path']);d=read(p);assert sha(p)==match['sha256'] and d['exit_code']==0
  assert d['source_sha256']==sha(source)
  if d.get('olean_sha256'):assert d['olean_sha256']==sha(obj)
  if d.get('object_sha256'):assert d['object_sha256']==sha(obj)
  if 'log_path' in match:
   assert sha(pathlib.Path(match['log_path']))==match['log_sha256_now']
  else:
   lp=pathlib.Path(d.get('log_path',str(p.with_suffix('.log'))))
   if not lp.is_file():lp=p.with_suffix('.txt')
   assert lp.is_file(),lp
   legacy_current_logs.append({'module':s['module'],'path':str(lp),'sha256_now':sha(lp),
    'historical_log_hash_not_available':True})
assert set(limits)==set(bindings['inherited_binding_limits'])
base=e['base_environment'];assert sha(pathlib.Path(base['path']))==base['sha256']
assert not (root/'objects/DifferentialGeometry').exists()
points=read(root/'build/CornerGermPoints-001.json');assert points['exit_code']==0
for p in (root/'build').glob('CornerGermLocal-*.json'):
 assert read(p)['started_at']>points['finished_at']
metadata=[]
for p in sorted((root/'build').glob('*FAILURE*.json')):
 d=read(p);assert 'check_command' in d and 'command' not in d
 assert sha(pathlib.Path(d['source_snapshot']))==d['source_snapshot_sha256']
 assert sha(pathlib.Path(d['log_path']))==d['log_sha256'];metadata.append(str(p))
v={'kind':'actual_source_object_receipt_and_all_owned_gate_verification','status':'PASS',
 'verified_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'verifier_sha256':sha(pathlib.Path(__file__)),'official_compiler':{'path':str(lean),'sha256':sha(lean),'version_output':version},
 'frozen_target_source_sha256':freeze['source_sha256'],'target_before_proof_build_chronology':'PASS',
 'current_successful_receipts':success,'compiler_attempts_checked':len(attempts),'failure_receipts':failures,
 'metadata_failure_receipts':metadata,'owned_module_count':len(modules),'owned_declaration_count':total,
 'module_counts':counts,'private_declaration_count':private,'internal_detail_declaration_count':internal,
 'supplier_binding_verification':{'path':str(bindingp),'sha256':sha(bindingp),'supplier_count':len(bindings['suppliers']),
 'source_receipt_bound_count':bound,'inherited_binding_limits':limits,'legacy_current_logs':legacy_current_logs},
 'no_dependency_rebuild_or_new_overlay':True,'remaining_gap_for_frozen_targets':None,'temporary_core_hypotheses':[],
 'remaining_application_gap':'CD final whole-open-edge/frame-class assembly remains separately owned; endpoints time0/1, prescribed framing/obstruction vanishing, embedded Whitney/DET, cancellation and original theorem remain outside this helper.',
 'commit_sha':None}
(root/'build/verification.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','compiler_attempts_checked','owned_module_count','owned_declaration_count','private_declaration_count','internal_detail_declaration_count']},indent=2))
