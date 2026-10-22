#!/usr/bin/env python3
"""Verify the frozen actual original mixed-triple cover packet and seal its handoff."""
import datetime, hashlib, json, pathlib, re
root = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
def seal(p, value):
    b = json.dumps(value, indent=2) + '\n'
    if p.exists():
        assert p.read_text() == b, ('immutable seal mismatch', str(p))
    else:
        with p.open('x') as f: f.write(b)
start = read(root/'provenance/START.json')
cfg = read(root/'environment/environment.json')
prep = read(root/'provenance/PREPARATION.json')
assert cfg['scope'] == str(root)
assert cfg['LEAN_PATH'].split(':')[0] == str(root/'objects')
assert cfg['watchdog'] == dict(timeout_seconds=240, rss_limit_bytes=5*1024**3, poll_seconds=0.25)
assert cfg['max_seconds'] == 240 and cfg['max_rss_gb'] == 5
assert sha(root/'environment/environment.json') == prep['author_environment_sha256']
assert sha(root/'environment/build.py') == prep['wrapper_sha256']
assert sha(root/'provenance/ROOT_PREPARED_ENVIRONMENT.json') == prep['prepared_environment_sha256']
prepared = read(root/'provenance/ROOT_PREPARED_ENVIRONMENT.json')
assert cfg['LEAN_PATH'] == prepared['LEAN_PATH']
compiler = read(root/'provenance/COMPILER_CHECK.json')
assert compiler['exit_code'] == 0 and 'version 4.35.0,' in compiler['version'] and 'Release' in compiler['version']
assert cfg['lean'] == compiler['compiler'] and sha(pathlib.Path(cfg['lean'])) == compiler['sha256']
freeze = read(root/'TARGET_FREEZE.json')
target = root/'source/MixedTripleCoverTarget.lean'
spec = pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_mixed_triple_cover_next_spec/source/MixedTripleCoverTarget.lean')
assert sha(target) == sha(spec) == freeze['source_sha256'] == '11dfabf5908748ba1d7506c85876099663ad24e88508d46bf684bffb1d2a7e90'
assert sha(pathlib.Path(freeze['receipt'])) == freeze['receipt_sha256']
fr = read(pathlib.Path(freeze['receipt']))
assert fr['exit_code'] == 0 and fr['finished_at'] < freeze['frozen_at']
sr = read(root/'provenance/SPEC_MixedTripleCoverTarget-002.json')
assert sr['exit_code'] == 0 and sr['source_sha256'] == sha(target)
assert sha(root/'provenance/SPEC_MixedTripleCoverTarget-002.log') == sr['log_sha256']
assert sha(root/'provenance/SPEC_MixedTripleCoverTarget-002.source.lean.txt') == sha(target)
spec_attempts = []
for p in sorted((root/'provenance').glob('SPEC_MixedTripleCoverTarget-*.json')):
    rr = read(p)
    for key, suffix, hk in [('source_snapshot','.source.lean.txt','source_sha256'), ('log_path','.log','log_sha256')]:
        snap = root/'provenance'/('SPEC_'+pathlib.Path(rr[key]).name)
        assert sha(snap) == rr[hk]
    spec_attempts.append(dict(receipt=str(p), receipt_sha256=sha(p), exit_code=rr['exit_code'], source_sha256=rr['source_sha256'], log_sha256=rr['log_sha256']))
assert len(spec_attempts) == 2 and sum(x['exit_code'] != 0 for x in spec_attempts) == 1
attempts = []; selected = []; by_module = {}
for p in sorted((root/'build').glob('*.json')):
    r = read(p)
    for k,h in [('source_snapshot','source_snapshot_sha256'), ('log_path','log_sha256'), ('environment_snapshot','environment_sha256'), ('wrapper_snapshot','wrapper_sha256')]:
        assert sha(pathlib.Path(r[k])) == r[h], (p,k)
    assert r['source_sha256'] == r['source_sha256_after'] == r['source_snapshot_sha256']
    assert r['environment_sha256'] == r['environment_sha256_after'] == sha(root/'environment/environment.json')
    assert r['wrapper_sha256'] == r['wrapper_sha256_after'] == sha(root/'environment/build.py')
    assert r['command'][0] == cfg['lean'] and '-DmaxHeartbeats=8000000' in r['command'] and r['cwd'] == str(root)
    if r['module'] != 'MixedTripleCoverTarget': assert freeze['frozen_at'] < r['started_at']
    assert read(pathlib.Path(r['environment_snapshot']))['watchdog'] == cfg['watchdog']
    attempts.append(dict(receipt=str(p), receipt_sha256=sha(p), module=r['module'], exit_code=r['exit_code'], watchdog_reason=r['watchdog_reason'], source_sha256=r['source_sha256'], log_sha256=r['log_sha256'], warnings=pathlib.Path(r['log_path']).read_text().count(': warning:'), peak_rss_bytes=r['peak_rss_bytes']))
for s in sorted((root/'source').glob('*.lean')):
    assert not re.search(r'\b(sorry|admit|sorryAx)\b', s.read_text()), s
    candidates = [(p,read(p)) for p in (root/'build').glob(s.stem+'-*.json')]
    p,r = max(((p,r) for p,r in candidates if r['exit_code'] == 0 and r['source_sha256'] == sha(s)), key=lambda t:t[0].name)
    assert sha(pathlib.Path(r['olean_path'])) == r['olean_sha256'] and not r['watchdog_reason']
    assert ': warning:' not in pathlib.Path(r['log_path']).read_text(), p
    x = dict(module=s.stem, source=str(s), source_sha256=sha(s), receipt=str(p), receipt_sha256=sha(p), olean=r['olean_path'], olean_sha256=r['olean_sha256'], log=r['log_path'], log_sha256=r['log_sha256'], warning_count=0)
    selected.append(x); by_module[s.stem] = (x,r)
assert set(by_module) == {'MixedTripleCoverTarget', 'ActualMixedTripleBumps', 'MixedTripleCoverLocal', 'OriginalMixedTripleGeometry', 'MixedTripleFiniteCoverCore', 'MixedTripleCoverRawConsumer', 'AuditMixedTripleFiniteCover'}
for m,(x,r) in by_module.items():
    for parent in re.findall(r'^import (\w+)$', pathlib.Path(x['source']).read_text(), re.M):
        if parent in by_module: assert by_module[parent][1]['finished_at'] < r['started_at'], (m,parent)
raw = target.read_text().split('def mixedTripleFiniteCoverTarget : Prop :=\n',1)[1].split('\nend Poincare4D.ActualMixedTripleFiniteCover',1)[0].rstrip()
consumer = (root/'source/MixedTripleCoverRawConsumer.lean').read_text().split('theorem exact_raw_mixed_triple_finite_cover :\n',1)[1].split(' :=\n',1)[0]
assert raw == consumer
main = (root/'source/MixedTripleFiniteCoverCore.lean').read_text()
assert 'theorem mixedTripleFiniteCoverTarget_holds : mixedTripleFiniteCoverTarget := by' in main
assert 'theorem empty_original_mixed_triple_cover' in main
for cpfile, objdir in [('CHECKPOINT1_ACTUAL_LOCAL_DATA.json','checkpoint1_objects'), ('CHECKPOINT2_COMPACTNESS_AND_FINITE_COVER.json','checkpoint2_objects')]:
    cp = read(root/cpfile)
    for x in cp['modules']:
        assert sha(pathlib.Path(x['receipt'])) == x['receipt_sha256']
        assert sha(root/objdir/(x['module']+'.olean')) == x['olean_sha256']
assert read(root/'CHECKPOINT1_ACTUAL_LOCAL_DATA.json')['local_raw_data_produced']
assert read(root/'CHECKPOINT2_COMPACTNESS_AND_FINITE_COVER.json')['full_frozen_target_proved']
gate,gr = by_module['AuditMixedTripleFiniteCover']; log = pathlib.Path(gate['log']).read_text()
marker = 'ACTUAL_MIXED_TRIPLE_FINITE_COVER_FULL_TARGET_ALL_OWNED_STD3_SAFETY_PASS'
assert marker in log and 'ACTUAL_TWO_DISK_BUMPS_FIXED_SPHERE_COMPACT_NOT_FINITE_TRIPLE_SET_EMPTY_COVER_ALL_POSITIVE_SCALES' in log
counts = {m:int(n) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)$',log,re.M)}
rows = re.findall(r'^AUDIT\t[^\n]+$',log,re.M)
total = int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1])
assert total == sum(counts.values()) == len(rows) and set(counts) == set(by_module)
for x,r in by_module.values(): assert r['finished_at'] <= gr['finished_at']
suppliers = read(root/'provenance/DIRECT_SUPPLIERS.json'); assert len(suppliers) == 8
for x in suppliers:
    for k in ['source','olean','receipt','log']:
        assert sha(pathlib.Path(x[k])) == x[k+'_sha256']
        if k != 'olean': assert sha(pathlib.Path(x[k+'_snapshot'])) == x[k+'_sha256']
    rr = read(pathlib.Path(x['receipt_snapshot']))
    assert rr['exit_code'] == 0 and rr['source_sha256'] == x['source_sha256'] and rr['olean_sha256'] == x['olean_sha256']
    resolved = next(pathlib.Path(d)/(x['module']+'.olean') for d in cfg['LEAN_PATH'].split(':') if (pathlib.Path(d)/(x['module']+'.olean')).exists())
    assert sha(resolved) == x['olean_sha256']
remaining = read(root/'REMAINING_DAG.json')
assert remaining['assigned_target_proved'] and remaining['pending_in_assigned_target'] == []
assert not remaining['global_mixed_triple_avoidance_proved'] and not remaining['original_relative_mixed_position_proved'] and not remaining['Casson_DET_proved']
timing = read(root/'provenance/DELIVERY_TIME.json')
deadline = datetime.datetime.fromisoformat(start['deadline'].replace('Z','+00:00'))
assert datetime.datetime.fromisoformat(gr['finished_at']) < deadline
assert datetime.datetime.fromisoformat(timing['prepared_at']) < deadline
assert str(total) in (root/'REPORT.md').read_text()
failed = [a for a in attempts if a['exit_code'] != 0]
seal(root/'FINAL_VERIFICATION.json', dict(status='PASS', exact_frozen_target=True, literal_expanded_raw_consumer=True, current_sources_and_oleans_match_receipts=True, all_attempt_snapshots_and_logs_verified=True, all_owned_count=total, all_owned_std3_and_safety=True, eight_named_supplier_receipts_and_resolution_verified=True, before_deadline=True, verification_time=timing['prepared_at'], verifier_sha256=sha(pathlib.Path(__file__))))
seal(root/'BUILD_ACCOUNTING.json', dict(attempts=attempts, attempt_count=len(attempts), successful_attempts=len(attempts)-len(failed), failed_attempts=len(failed), warning_attempts_preserved=[a for a in attempts if a['warnings']], pre_freeze_spec_attempts_preserved=spec_attempts, watchdog_kills=[a for a in attempts if a['watchdog_reason']], peak_rss_bytes=max(a['peak_rss_bytes'] for a in attempts), current_warning_count=0))
seal(root/'CHECKPOINT3_FULL_RAW_COVER_AND_SAFETY.json', dict(status=marker, unchanged_full_target_proved=True, expanded_raw_consumer_proved=True, empty_cover_branch_proved=True, all_owned_count=total, module_counts=counts, modules=selected, gate=gate))
local_only = lambda p:any(part.endswith('objects') for part in p.relative_to(root).parts)
future = {'HOST_COMMIT_FILES.json', 'RECEIPT.json', 'MANIFEST.json'}
files = sorted({str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)} | future)
seal(root/'HOST_COMMIT_FILES.json', dict(scope=str(root), paths=files, files=[dict(path=f, sha256=sha(root/f), bytes=(root/f).stat().st_size) for f in files if f not in future], excluded=['objects/','checkpoint1_objects/','checkpoint2_objects/'], host_is_commit_owner=True, author_git_used=False, author_commit_sha=None, hash_self_reference_exclusions=sorted(future)))
receipt = dict(task=start['task'], contract=start['contract'], spec_commit_supplied=start['spec_commit_supplied'], predecessor_host_commit_supplied=start['predecessor_host_commit_supplied'], status=marker, unchanged_full_target_proved=True, expanded_frozen_raw_consumer_proved=True, actual_two_disjoint_compact_disk_bumps_produced=True, native_target_and_six_dimensional_source_charts_produced=True, whole_core_in_buffer_and_source_chart=True, compact_sourceBuffer_contains_supports_and_two_projections=True, fixed_sphere_g_unchanged=True, third_disk_substitution=False, compactness_from_actual_finite_self_pairs_and_compact_sphere=True, mixed_triple_finiteness_assumed=False, mixed_triple_finiteness_claimed=False, finite_subcover_derived=True, empty_cover_branch_proved=True, residuals_for_every_positive_epsilon=True, additional_success_assumptions_added=False, actual_local_Sard_patch_duplicated=False, common_ball_producer_duplicated=False, global_mixed_triple_avoidance_claimed=False, original_relative_mixed_position_claimed=False, Casson_DET_proved=False, project_theorem_proved=False, target_freeze=freeze, all_owned_declarations=total, module_counts=counts, private_generated_included=True, private_present=sum(x.split('\t')[2]=='true' for x in rows), generated_present=sum(x.split('\t')[3]=='true' for x in rows), allowed_axioms=['propext','Classical.choice','Quot.sound'], rejected=['sorryAx','owned axiom','unsafe','partial','implementedBy'], current_warning_count=0, compiler=compiler, selected_builds=selected, preserved_failed_builds=failed, gate=gate, named_suppliers_and_reference_templates=suppliers, per_build_limits=dict(seconds=240, wrapper_heartbeats=8000000, RSS_bytes=5*1024**3), bounded_task_seconds=start['bounded_task_seconds'], timing=timing, remaining_dag_sha256=sha(root/'REMAINING_DAG.json'), host_commit_files_sha256=sha(root/'HOST_COMMIT_FILES.json'), git_used=False, models_dispatched=False, foreign_writes=False, previous_scope_sources_rewritten=False, dependencies_rebuilt=False, full_bank_scan=False, UI_used=False, pushed=False, network_account_billing_changes=False)
seal(root/'RECEIPT.json',receipt)
seal(root/'MANIFEST.json',dict(status=marker, scope=str(root), artifacts=[dict(path=str(p), sha256=sha(p), bytes=p.stat().st_size) for p in sorted(root.rglob('*')) if p.is_file() and not local_only(p) and p!=root/'MANIFEST.json']))
assert set(files) == {str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and not local_only(p)}
print('PASS unchanged actual original mixed-triple finite cover target, literal raw consumer and empty cover branch; ALL'+str(total)+' std3/safety; '+str(len(selected))+' modules; '+str(len(attempts))+' attempts, '+str(len(failed))+' failures preserved')
print('Assigned geometric cover target complete. Actual finite mixed-triple avoidance, common balls, full original relative mixed position, Casson and DET remain outside this packet.')
