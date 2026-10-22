#!/usr/bin/env python3
"""Source/object/chronology and all-owned gate verification, including failures."""
import datetime,hashlib,json,pathlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
ep=root/'environment/environment.json';e=read(ep);lean=pathlib.Path(e['lean'])
assert sha(lean)=='d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf'
version=subprocess.check_output([str(lean),'--version'],text=True).strip()
assert '4.35.0' in version and 'Release' in version
f=read(root/'TARGET_FREEZE.json');fr=pathlib.Path(f['target_receipt']);fd=read(fr)
assert fd['exit_code']==0 and sha(fr)==f['target_receipt_sha256']
assert sha(root/'source/PlumbingPastingTarget.lean')==fd['source_sha256']==f['source_sha256']
assert f['proof_sources_present']==[] and f['desired_success_inputs']==[]
configs={sha(p):p for p in (root/'environment').glob('*.json')}
success={};fails=[];attempts=[]
for p in sorted((root/'build').glob('*.json')):
 d=read(p)
 if 'command' not in d:continue
 cmd=d['command'];m=d['module'];assert cmd[0]==str(lean)
 assert '-DautoImplicit=false' in cmd and '-DmaxHeartbeats=8000000' in cmd
 assert d['source_sha256']==d['source_sha256_after']==sha(pathlib.Path(d['source_snapshot']))==d['source_snapshot_sha256']
 assert sha(pathlib.Path(d['log_path']))==d['log_sha256']
 assert d['environment_sha256'] in configs
 assert pathlib.Path(cmd[4])==root/'source'/(m+'.lean') and pathlib.Path(cmd[-1])==root/'objects'/(m+'.olean')
 if m!='PlumbingPastingTarget':assert d['started_at']>fd['finished_at'] and d['started_at']>f['frozen_at']
 attempts.append(str(p))
 if d['exit_code']:
  fails.append(str(p));continue
 if sha(root/'source'/(m+'.lean'))==d['source_sha256']:
  assert sha(pathlib.Path(d['olean_path']))==d['olean_sha256']
  success[m]={'receipt':str(p),'receipt_sha256':sha(p),'source_sha256':d['source_sha256'],'olean_sha256':d['olean_sha256']}
mods={p.stem for p in (root/'source').glob('*.lean')}
assert mods==set(success) and len(mods)==12
log=pathlib.Path(read(pathlib.Path(success['AuditPlumbingPasting']['receipt']))['log_path']).read_text()
counts={m:int(n) for m,n in re.findall(r'^MODULE\t([^\t]+)\t(\d+)$',log,re.M)}
assert set(counts)==mods and all(counts.values())
total=int(re.search(r'^COUNT\t(\d+)$',log,re.M).group(1));assert total==sum(counts.values())
records=[line.split('\t') for line in log.splitlines() if line.startswith(('AUDIT\t','AUDIT_CURRENT\t'))]
assert len(records)==total
required=['exact_old_target_type','expanded_supported_family_consumer','actual_supported_family','actual_axis_convex_jet','actual_branch_uniform_convex_room','actual_source_bumps_pairwise','finite_paste_smooth','actual_supported_branch_piece','supported_piece_native_rank']
for name in required:assert any('Poincare4D.ActualGlobalPlumbingPasting.'+name in line for line in records),name
for marker in ['PLUMBING_PASTING_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS','PLUMBING_PASTING_RAW_SUPPORTED_FAMILY_CONSUMERS_PASS','PLUMBING_PASTING_EXACT_FULL_TARGET_OPEN']:assert marker in log
bindings=read(root/'environment/supplier_bindings.json')
for s in bindings['suppliers']:
 for k in ['source','selected_object']:
  item=s[k];assert sha(pathlib.Path(item['path']))==item['sha256']
 selected=next(pathlib.Path(b)/(s['module']+'.olean') for b in e['LEAN_PATH'].split(':') if (pathlib.Path(b)/(s['module']+'.olean')).is_file())
 assert selected.resolve()==pathlib.Path(s['selected_object']['path']).resolve()
 for item in s['matching_success_receipts']:
  p=pathlib.Path(item['path']);d=read(p);assert sha(p)==item['sha256'] and d['exit_code']==0
  assert d['source_sha256']==s['source']['sha256']
  oh=d.get('olean_sha256') or d.get('object_sha256')
  if oh:assert oh==s['selected_object']['sha256']
  if item['log']:assert sha(pathlib.Path(item['log']['path']))==item['log']['sha256_now']
for b in e['base_environments']:assert sha(pathlib.Path(b['path']))==b['sha256']
assert not (root/'objects/DifferentialGeometry').exists()
family=(root/'source/PlumbingPastingFamily.lean').read_text();local=(root/'source/PlumbingPastingLocal.lean').read_text()
assert family.count('actualPlumbingJetTarget_holds X d hd S hS hr hi P hcenters')==1
assert 'let C := P.normal_form i' in family and 'C.right_inverse' in family
assert 'actual_supported_branch_piece' in family
assert 'nativeChartSupportedPastingTarget_holds' in local
assert 'actual_branch_uniform_convex_room' in local
assert 'actualGlobalPlumbingPastingTarget_holds' not in '\n'.join(p.read_text() for p in (root/'source').glob('*.lean'))

metadata=[]
for p in sorted((root/'build').glob('METADATA_FAILURE-*.json')):
 d=read(p);assert 'check_command' in d and 'command' not in d
 assert sha(pathlib.Path(d['source_snapshot']))==d['source_snapshot_sha256']
 assert sha(pathlib.Path(d['log_path']))==d['log_sha256'];metadata.append(str(p))
v={'status':'PASS','kind':'actual_kernel_author_receipts_and_allowned_gate','verified_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'verifier_sha256':sha(pathlib.Path(__file__)),'official_compiler':{'path':str(lean),'sha256':sha(lean),'version_output':version},'frozen_raw_target_before_proof':'PASS','current_successful_receipts':success,'compiler_attempts_checked':len(attempts),'failure_receipts':fails,'metadata_failure_receipts':metadata,'owned_module_count':len(mods),'owned_declaration_count':total,'module_counts':counts,'private_declaration_count':sum(x[-3]=='true' for x in records),'internal_detail_declaration_count':sum(x[-2]=='true' for x in records),'exact_raw_and_native_consumers':required,'supplier_count':len(bindings['suppliers']),'supplier_binding_limits':bindings['historical_receipt_limits'],'actual_supplier_instantiation':'PASS: compact convex jets and native chart paste instantiated on actual branch data','proved_checkpoint':'actual native smooth supported pieces for BOTH branches and full zero-section rank, plus generic finite disjoint assembly','full_nonempty_target_status':'OPEN','remaining_gap_for_frozen_target':'exact old full global CompatiblePlumbingData not yet constructed','temporary_core_hypotheses':[],'remaining_DAG':['translate and assemble actual finite supported branch pieces into a single original-source H','retain labels and choose finite common inner source/normal radii including center interior rooms','apply native compact full-rank room supplier and construct exact old CompatiblePlumbingData','expanded ORIGINAL A/D-only full consumer','framing/DET, cancellation, proper assembly/product, original theorem'],'commit_sha':None,'no_git_used':True}
(root/'build/verification.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','compiler_attempts_checked','owned_module_count','owned_declaration_count','private_declaration_count','internal_detail_declaration_count']},indent=2))
