#!/usr/bin/env python3
"""Verify source-faithful original compression coordinate/rank proof packet."""
import datetime,hashlib,json,pathlib,re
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
assert cfg['watchdog']==dict(rss_limit_bytes=5*1024**3,timeout_seconds=240,poll_seconds=0.2)
compiler=read(root/'provenance/COMPILER_CHECK.json')
assert compiler['exit_code']==0 and 'version 4.35.0,' in compiler['version'] and 'Release' in compiler['version']
assert cfg['lean']==compiler['compiler'] and sha(pathlib.Path(cfg['lean']))==compiler['sha256']
freeze=read(root/'TARGET_FREEZE.json');target=root/'source/CompressionHemisphereRankTarget.lean'
spec=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_compression_hemisphere_rank_next_spec/source/CompressionHemisphereRankTarget.lean')
assert sha(target)==sha(spec)==freeze['source_sha256']=='e888401e7b1d0dd14d9e1dab7c0992482215df8860b32a2eeeadda9e8fffb789'
assert sha(pathlib.Path(freeze['receipt']))==freeze['receipt_sha256']
fr=read(pathlib.Path(freeze['receipt']));assert fr['exit_code']==0 and fr['finished_at']<freeze['frozen_at']
spec_receipts=list((root/'provenance').glob('SPEC_CompressionHemisphereRankTarget-*.json'));assert spec_receipts
for p in spec_receipts:
 r=read(p);assert r['exit_code']==0 and r['source_sha256']==freeze['source_sha256']
 assert sha(root/'provenance'/('SPEC_'+pathlib.Path(r['log_path']).name))==r['log_sha256']
attempts=[];selected=[];by_module={}
for p in sorted((root/'build').glob('*.json')):
 r=read(p)
 for k,h in [('source_snapshot','source_snapshot_sha256'),('log_path','log_sha256'),('environment_snapshot','environment_sha256'),('wrapper_snapshot','wrapper_sha256')]:assert sha(pathlib.Path(r[k]))==r[h],(p,k)
 assert r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256']
 assert r['environment_sha256']==r['environment_sha256_after']==sha(root/'environment/environment.json')
 assert r['wrapper_sha256']==r['wrapper_sha256_after']==sha(root/'environment/build.py')
 assert r['command'][0]==cfg['lean'] and '-DmaxHeartbeats=8000000' in r['command'] and r['cwd']==str(root)
 if r['module']!='CompressionHemisphereRankTarget':assert freeze['frozen_at']<r['started_at']
 assert read(pathlib.Path(r['environment_snapshot']))['watchdog']==cfg['watchdog']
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
raw=target.read_text();consumer=(root/'source/CompressionHemisphereRankRawConsumers.lean').read_text()
a=raw.split('def compressionCoordinatesSmoothTarget : Prop :=\n',1)[1].split('\n/-- Native derivative',1)[0].rstrip()
b=raw.split('def compressionHemisphereRankTarget : Prop :=\n',1)[1].split('\nend Poincare4D.ActualCompressionHemisphereRankSpec',1)[0].rstrip()
assert a==consumer.split('theorem exact_raw_compression_coordinates_smooth :\n',1)[1].split(' :=\n',1)[0]
assert b==consumer.split('theorem exact_raw_compression_hemisphere_rank :\n',1)[1].split(' :=\n',1)[0]
assert 'theorem compressionCoordinatesSmoothTarget_holds : compressionCoordinatesSmoothTarget :=' in (root/'source/CompressionCoordinateDifferentials.lean').read_text()
main=(root/'source/CompressionHemisphereRankMain.lean').read_text()
assert 'theorem compressionHemisphereRankTarget_holds : compressionHemisphereRankTarget :=' in main
assert 'theorem original_pole_derivative_injective' in main and 'theorem original_closed_cap_region_derivative_injective' in main
for x in read(root/'CHECKPOINT1_SMOOTHNESS_AND_NATIVE_CHAIN.json')['modules']:
 assert sha(pathlib.Path(x['receipt']))==x['receipt_sha256']
 assert sha(root/'checkpoint1_objects'/(x['module']+'.olean'))==x['olean_sha256']
gate,gr=by_module['AuditCompressionHemisphereRank'];log=pathlib.Path(gate['log']).read_text()
marker='ACTUAL_COMPRESSION_COORDINATES_SMOOTH_AND_HEMISPHERE_RANK_ALL_OWNED_STD3_SAFETY_PASS'
assert marker in log and 'ORIGINAL_COORDINATES_TRUE_RADIAL_TANGENT_RANGE_POLES_INCLUDED_NO_GLOBAL_INJECTIVITY_OR_WHOLE_COMPRESSION_CLAIM' in log
counts={m:int(n) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',log,re.M)}
rows=re.findall(r'^AUDIT\t[^\n]+$',log,re.M);total=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1])
assert total==sum(counts.values())==len(rows) and set(counts)==set(by_module)
for x,r in by_module.values():assert r['finished_at']<=gr['finished_at']
suppliers=read(root/'provenance/DIRECT_SUPPLIERS.json');assert len(suppliers)==6
for x in suppliers:
 for k in ['source','olean']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256']
 if 'receipt' in x:
  for k in ['receipt','log']:assert sha(pathlib.Path(x[k]))==x[k+'_sha256']
  rr=read(pathlib.Path(x['receipt']));assert rr['exit_code']==0 and rr['source_sha256']==x['source_sha256'] and rr['olean_sha256']==x['olean_sha256']
 else:assert x['module']=='CanonicalCellSphere' and 'receipt_status' in x
 resolved=next(pathlib.Path(d)/(x['module']+'.olean') for d in cfg['LEAN_PATH'].split(':') if (pathlib.Path(d)/(x['module']+'.olean')).exists())
 assert sha(resolved)==x['olean_sha256']
deadline=datetime.datetime.fromisoformat(start['deadline'].replace('Z','+00:00'));timing=read(root/'provenance/DELIVERY_TIME.json')
assert datetime.datetime.fromisoformat(gr['finished_at'])<deadline and datetime.datetime.fromisoformat(timing['prepared_at'])<deadline
remaining=read(root/'REMAINING_DAG.json')
assert remaining['global_original_coordinates_smooth_target_proved'] and remaining['original_hemisphere_rank_target_proved'] and remaining['pending_in_assigned_targets']==[]
assert not remaining['global_capCoord_injectivity_claimed'] and not remaining['whole_compression_sphere_immersion_proved']
failed=[a for a in attempts if a['exit_code']!=0]
seal(root/'BUILD_ACCOUNTING.json',dict(attempts=attempts,attempt_count=len(attempts),successful_attempts=len(attempts)-len(failed),failed_attempts=len(failed),watchdog_kills=[a for a in attempts if a['watchdog_reason']],peak_rss_bytes=max(a['peak_rss_bytes'] for a in attempts),current_warning_count=0))
seal(root/'CHECKPOINT2_BOTH_TARGETS.json',dict(status=marker,global_smoothness_target_proved=True,hemisphere_rank_target_proved=True,poles_explicitly_consumed=True,closed_cap_region_consumer_proved=True,all_owned_count=total,module_counts=counts,modules=selected,gate=gate))
local_only=lambda p:any(part.endswith('objects') for part in p.relative_to(root).parts)
future={'HOST_COMMIT_FILES.json','RECEIPT.json','MANIFEST.json'}
files=sorted({str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}|future)
seal(root/'HOST_COMMIT_FILES.json',dict(scope=str(root),paths=files,files=[dict(path=f,sha256=sha(root/f),bytes=(root/f).stat().st_size) for f in files if f not in future],excluded=['objects/','checkpoint1_objects/'],host_is_commit_owner=True,author_git_used=False,author_commit_sha=None,hash_self_reference_exclusions=sorted(future)))
receipt=dict(task='CX-CODEX2-ACTUAL-COMPRESSION-HEMISPHERE-RANK',contract=start['contract'],spec_commit_supplied=start['spec_commit_supplied'],predecessor_host_commit_supplied=start['predecessor_host_commit_supplied'],status=marker,global_original_coordinates_smooth_target_proved=True,original_hemisphere_rank_target_proved=True,exact_original_projection_equalities_proved=True,true_inclusion_native_chain_rule_proved=True,literal_cap_scalar_retained=True,radial_tangent_range_and_injectivity_reused=True,poles_explicitly_consumed=True,both_literal_expanded_raw_consumers_proved=True,closed_cap_region_consumer_proved=True,nonpolar_success_assumption_added=False,globally_fixed_horizontal_tangent_plane_assumed=False,global_capCoord_injectivity_claimed=False,equator_rank_claimed=False,open_constant_germ_at_threshold_assumed=False,Boundaryless_assumed=False,whole_compression_sphere_immersion_proved=False,project_theorem_proved=False,target_freeze=freeze,all_owned_declarations=total,module_counts=counts,private_generated_included=True,private_present=sum(x.split('\t')[2]=='true' for x in rows),generated_present=sum(x.split('\t')[3]=='true' for x in rows),allowed_axioms=['propext','Classical.choice','Quot.sound'],rejected=['sorryAx','owned axiom','unsafe','partial','implementedBy'],current_warning_count=0,compiler=compiler,selected_builds=selected,preserved_failed_builds=failed,gate=gate,suppliers=suppliers,per_build_limits=dict(seconds=240,heartbeats=8000000,RSS_bytes=5*1024**3),bounded_task_seconds=start['bounded_task_seconds'],timing=timing,remaining_dag_sha256=sha(root/'REMAINING_DAG.json'),host_commit_files_sha256=sha(root/'HOST_COMMIT_FILES.json'),git_used=False,models_dispatched=False,foreign_writes=False,previous_scope_sources_rewritten=False,dependencies_rebuilt=False,full_bank_scan=False,UI_used=False,pushed=False,network_account_billing_changes=False)
seal(root/'RECEIPT.json',receipt)
seal(root/'MANIFEST.json',dict(status=marker,scope=str(root),artifacts=[dict(path=str(p),sha256=sha(p),bytes=p.stat().st_size) for p in sorted(root.rglob('*')) if p.is_file() and not local_only(p) and p!=root/'MANIFEST.json']))
assert set(files)=={str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}
print('PASS unchanged original compression coordinate smoothness and hemisphere rank, literal raw consumers, explicit poles and closed-cap region; ALL'+str(total)+' std3/safety; '+str(len(selected))+' modules; '+str(len(attempts))+' attempts, '+str(len(failed))+' failures preserved')
print('No remaining input in the assigned targets. Profiles, transition rank and whole rounded-compression immersion remain separately owned/downstream.')
