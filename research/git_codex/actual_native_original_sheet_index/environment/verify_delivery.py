#!/usr/bin/env python3
"""Verify immutable source-bound builds and exact original-sheet index handoff."""
import datetime, hashlib, json, pathlib, re
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
def seal(p,v):
 b=json.dumps(v,indent=2)+'\n'
 if p.exists():assert p.read_text()==b,('immutable seal mismatch',str(p))
 else:
  with p.open('x') as f:f.write(b)
start=read(root/'provenance/START.json');cfg=read(root/'environment/environment.json')
assert cfg['scope']==str(root) and cfg['LEAN_PATH'].split(':')[0]==str(root/'objects')
assert cfg['watchdog']['timeout_seconds']==240 and cfg['watchdog']['rss_limit_bytes']==5*1024**3
compiler=read(root/'provenance/COMPILER_CHECK.json')
assert compiler['exit_code']==0 and 'version 4.35.0,' in compiler['version'] and 'Release' in compiler['version']
assert cfg['lean']==compiler['compiler'] and sha(pathlib.Path(cfg['lean']))==compiler['sha256']
freeze=read(root/'TARGET_FREEZE.json');target=root/'source/NativeSheetIndexTarget.lean'
spec=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_native_sheet_index_next_spec/source/NativeSheetIndexTarget.lean')
assert sha(target)==sha(spec)==freeze['source_sha256']=='1176d301ded194674e4cf2c457b782ff6b38ed47847c83a624d59b49c267f424'
assert sha(pathlib.Path(freeze['receipt']))==freeze['receipt_sha256']
fr=read(pathlib.Path(freeze['receipt']));assert fr['exit_code']==0 and fr['finished_at']<freeze['frozen_at']
sr=read(root/'provenance/SPEC_Target002.receipt.json')
assert sr['exit_code']==0 and sr['source_sha256']==freeze['source_sha256'] and sha(root/'provenance/SPEC_Target002.log')==sr['log_sha256']
attempts=[];selected=[];by_module={}
for p in sorted((root/'build').glob('*.json')):
 r=read(p)
 for k,h in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256'),('wrapper_snapshot','wrapper_sha256')]:assert sha(pathlib.Path(r[k]))==r[h],(p,k)
 assert r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256']
 assert r['environment_sha256']==r['environment_sha256_after']==sha(root/'environment/environment.json')
 assert r['wrapper_sha256']==r['wrapper_sha256_after']==sha(root/'environment/build.py')
 assert r['command'][0]==cfg['lean'] and '-DmaxHeartbeats=8000000' in r['command'] and r['cwd']==str(root)
 if r['module']!='NativeSheetIndexTarget':assert freeze['frozen_at']<r['started_at']
 e=read(pathlib.Path(r['environment_snapshot']))
 assert e['watchdog']==cfg['watchdog']
 attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),module=r['module'],exit_code=r['exit_code'],watchdog_reason=r['watchdog_reason'],source_sha256=r['source_sha256'],log_sha256=r['log_sha256'],warnings=pathlib.Path(r['log_path']).read_text().count(': warning:'),peak_rss_bytes=r['peak_rss_bytes']))
for s in sorted((root/'source').glob('*.lean')):
 assert not re.search(r'\b(sorry|admit|sorryAx)\b',s.read_text()),s
 candidates=[(p,read(p)) for p in (root/'build').glob(s.stem+'-*.json')]
 p,r=max(((p,r) for p,r in candidates if r['exit_code']==0 and r['source_sha256']==sha(s)),key=lambda x:x[0].name)
 assert sha(pathlib.Path(r['olean_path']))==r['olean_sha256'] and not r['watchdog_reason']
 assert ': warning:' not in pathlib.Path(r['log_path']).read_text(),p
 x=dict(module=s.stem,source=str(s),source_sha256=sha(s),receipt=str(p),receipt_sha256=sha(p),olean=r['olean_path'],olean_sha256=r['olean_sha256'],log=r['log_path'],log_sha256=r['log_sha256'],warning_count=0)
 selected.append(x);by_module[s.stem]=(x,r)
for m,(x,r) in by_module.items():
 for parent in re.findall(r'^import (\w+)$',pathlib.Path(x['source']).read_text(),re.M):
  if parent in by_module:assert by_module[parent][1]['finished_at']<r['started_at'],(m,parent)
raw=target.read_text();consumer=(root/'source/NativeSheetIndexRawConsumers.lean').read_text()
first=raw.split('def twoSheetGermIndexTarget : Prop :=\n',1)[1].split('\n/-- Actual original-g/band',1)[0].rstrip()
second=raw.split('def originalBandSphereIndexTarget : Prop :=\n',1)[1].split('\nend Poincare4D.ActualNativeSheetIndexSpec',1)[0].rstrip()
assert first==consumer.split('theorem exact_raw_two_sheet_germ_index :\n',1)[1].split(' :=\n',1)[0]
assert second==consumer.split('theorem exact_raw_original_band_sphere_index :\n',1)[1].split(' :=\n',1)[0]
assert 'theorem twoSheetGermIndexTarget_holds : twoSheetGermIndexTarget := by' in (root/'source/TwoSheetGermIndexCore.lean').read_text()
assert 'theorem originalBandSphereIndexTarget_holds : originalBandSphereIndexTarget := by' in (root/'source/OriginalBandSphereIndexMain.lean').read_text()
# The actual-band sum interface has exactly the original raw prefix; its unused
# geometric-edge binder is named _E solely to satisfy the linter.
cancel=(root/'source/NativeSheetIndexCancellation.lean').read_text().split('theorem original_band_two_endpoint_geometric_sum_zero_iff :\n',1)[1].split(' := by\n',1)[0]
prefix=second.split('    ∀ (j : ℝ),',1)[0].replace('(E : OpenTwoMatchedEdges','(_E : OpenTwoMatchedEdges')
assert cancel.startswith(prefix)
assert 'orientedSphereIndex oX f k γL γR 0 0 + orientedSphereIndex oX f k γL γR 1 1=0 ↔' in cancel
assert 'actualCoorientedArcIndex O T Q S v γL 0 + actualCoorientedArcIndex O T Q S v γL 1=0)' in cancel
for name,folder in [('CHECKPOINT1_GERM_DERIVATIVES.json','checkpoint1_objects'),('CHECKPOINT2_TWO_SHEET_GERM_TARGET.json','checkpoint2_objects')]:
 for x in read(root/name)['modules']:
  assert sha(pathlib.Path(x['receipt']))==x['receipt_sha256']
  assert sha(root/folder/(x['module']+'.olean'))==x['olean_sha256']
gate,gr=by_module['AuditNativeSheetIndex'];log=pathlib.Path(gate['log']).read_text()
marker='ACTUAL_NATIVE_ORIGINAL_SHEET_INDEX_BOTH_FROZEN_TARGETS_ALL_OWNED_STD3_SAFETY_PASS'
assert marker in log and 'ACTUAL_BAND_MAPS_SAME_SELECTED_V_NO_GERM_OR_SIGN_INPUT_NO_VANISHING_CLAIM' in log
counts={m:int(n) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',log,re.M)}
rows=re.findall(r'^AUDIT\t[^\n]+$',log,re.M);total=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1])
assert total==sum(counts.values())==len(rows) and set(counts)==set(by_module)
for x,r in by_module.values():assert r['finished_at']<=gr['finished_at']
suppliers=read(root/'provenance/DIRECT_SUPPLIERS.json');assert len(suppliers)==10
for x in suppliers:
 for k in ['source','olean','receipt','log']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256']
 rr=read(pathlib.Path(x['receipt']));assert rr['exit_code']==0 and rr['source_sha256']==x['source_sha256'] and rr['olean_sha256']==x['olean_sha256']
 resolved=next(pathlib.Path(d)/(x['module']+'.olean') for d in cfg['LEAN_PATH'].split(':') if (pathlib.Path(d)/(x['module']+'.olean')).exists())
 assert sha(resolved)==x['olean_sha256']
deadline=datetime.datetime.fromisoformat(start['deadline'].replace('Z','+00:00'))
timing=read(root/'provenance/DELIVERY_TIME.json')
assert datetime.datetime.fromisoformat(gr['finished_at'])<deadline and datetime.datetime.fromisoformat(timing['prepared_at'])<deadline
remaining=read(root/'REMAINING_DAG.json')
assert remaining['two_sheet_germ_target_proved'] and remaining['original_band_target_proved'] and remaining['pending_in_assigned_targets']==[]
assert not remaining['vanishing_proved'] and not remaining['arbitrary_family_labels_identified'] and not remaining['project_theorem_proved']
failed=[a for a in attempts if a['exit_code']!=0]
seal(root/'BUILD_ACCOUNTING.json',dict(attempts=attempts,attempt_count=len(attempts),successful_attempts=len(attempts)-len(failed),failed_attempts=len(failed),watchdog_kills=[a for a in attempts if a['watchdog_reason']],peak_rss_bytes=max(a['peak_rss_bytes'] for a in attempts),current_warning_count=0))
seal(root/'CHECKPOINT3_BOTH_TARGETS.json',dict(status=marker,two_sheet_germ_target_proved=True,original_band_target_proved=True,original_band_sum_zero_iff_proved=True,vanishing_proved=False,all_owned_count=total,module_counts=counts,modules=selected,gate=gate))
local_only=lambda p:any(part.endswith('objects') for part in p.relative_to(root).parts)
future={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
files=sorted({str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}|future)
seal(root/'HOST_COMMIT_FILES.json',dict(scope=str(root),paths=files,files=[dict(path=f,sha256=sha(root/f),bytes=(root/f).stat().st_size) for f in files if f not in future],excluded=['objects/','checkpoint1_objects/','checkpoint2_objects/'],host_is_commit_owner=True,author_git_used=False,author_commit_sha=None,hash_self_reference_exclusions=sorted(future)))
receipt=dict(task='CX-ACTUAL-NATIVE-ORIGINAL-SHEET-INDEX',contract=start['contract'],spec_commit_supplied=start['spec_commit'],predecessor_host_commit_supplied=start['predecessor_host_commit'],status=marker,two_sheet_germ_target_proved=True,original_band_target_proved=True,actual_source_diffeomorphism_derivative_retained=True,full_2D_germ_chain_rule_proved=True,actual_outward_source_changes_positive=True,exact_cL_cR_joint_determinant_identity_proved=True,corrected_ambient_index_comparison_proved=True,original_band_germs_and_smoothness_internally_produced=True,same_original_flow_level_slice_maps_retained=True,both_expanded_raw_consumers_proved=True,actual_endpoint_sum_vanishing_iff_proved=True,vanishing_proved=False,arbitrary_family_labels_identified=False,source_diffeomorphism_derivative_assigned_identity=False,successful_sign_or_germ_premise_added_to_original_band_target=False,new_orientation_constancy_hypothesis=False,Boundaryless_ambient_assumed=False,project_theorem_proved=False,target_freeze=freeze,all_owned_declarations=total,module_counts=counts,private_generated_included=True,private_present=sum(x.split('\t')[2]=='true' for x in rows),generated_present=sum(x.split('\t')[3]=='true' for x in rows),allowed_axioms=['propext','Classical.choice','Quot.sound'],rejected=['sorryAx','owned axiom','unsafe','partial','implementedBy'],current_warning_count=0,compiler=compiler,selected_builds=selected,preserved_failed_builds=failed,gate=gate,suppliers=suppliers,per_build_limits=dict(seconds=240,heartbeats=8000000,RSS_bytes=5*1024**3),bounded_task_seconds=start['bounded_task_seconds'],timing=timing,remaining_dag_sha256=sha(root/'REMAINING_DAG.json'),host_commit_files_sha256=sha(root/'HOST_COMMIT_FILES.json'),git_used=False,models_dispatched=False,foreign_writes=False,previous_scope_sources_rewritten=False,dependencies_rebuilt=False,full_bank_scan=False,UI_used=False,pushed=False,network_account_billing_changes=False)
seal(root/'RECEIPT.json',receipt)
seal(root/'MANIFEST.json',dict(status=marker,scope=str(root),artifacts=[dict(path=str(p),sha256=sha(p),bytes=p.stat().st_size) for p in sorted(root.rglob('*')) if p.is_file() and not local_only(p) and p!=root/'MANIFEST.json']))
assert set(files)=={str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}
print('PASS both unchanged original-sheet index targets, both expanded raw consumers and actual-band endpoint-sum iff; ALL'+str(total)+' std3/safety; '+str(len(selected))+' modules; '+str(len(attempts))+' attempts, '+str(len(failed))+' failures preserved')
print('No remaining input in the assigned two targets. Arbitrary labels, vanishing, before/after incidence comparison, Whitney/DET and cancellation remain downstream.')
