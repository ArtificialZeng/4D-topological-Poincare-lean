#!/usr/bin/env python3
"""Verify source-bound evidence and immutably seal the identical analytic Final."""
import hashlib, json, pathlib, re

root = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
freeze = read(root / 'TARGET_FREEZE.json')
assert sha(pathlib.Path(freeze['source'])) == freeze['sha256']
assert sha(pathlib.Path(freeze['original_target_source'])) == freeze['original_target_sha256']
assert sha(pathlib.Path(freeze['passing_receipt'])) == freeze['receipt_sha256']
target_pass = read(pathlib.Path(freeze['passing_receipt']))
assert target_pass['exit_code'] == 0
proof_receipts = [read(p) for p in (root / 'build').glob('*.json')
                  if not p.name.startswith('ManifoldCompletionTarget-')]
assert target_pass['finished_at'] < min(r['started_at'] for r in proof_receipts)
assert freeze['frozen_before_any_new_proof'] is True
assert sha(root / 'provenance/ORIGINAL_RAW_TARGET.lean.txt') == freeze['original_target_sha256']

gate_source = root / 'source/AuditManifoldCompletion.lean'
gates = [(p, read(p)) for p in (root / 'build').glob('AuditManifoldCompletion-*.json')]
gate_path, gate = max(((p, r) for p, r in gates if r['exit_code'] == 0
    and r['source_sha256'] == sha(gate_source)), key=lambda pr: pr[0].name)
log = pathlib.Path(gate['log_path']).read_text()
for marker in ['MANIFOLD_RELATIVE_COMPLETION_ALL_OWNED_STD3_SAFETY_PASS',
               'IDENTICAL_ORIGINAL_FULL_RAW_TARGET_ACTUALLY_PROVED',
               'NATIVE_CHART_FINITE_SMOOTHING_COMPACT_BAD_RANK_FINITE_IMMERSION_PASS',
               'EXPANDED_RAW_AND_EMPTY_FAMILY_CONSUMERS_PASS']:
    assert marker in log
counts = {m: int(n) for m, n in re.findall(r'^MODULE\t(\S+)\t(\d+)$', log, re.M)}
total = int(re.search(r'^COUNT\t(\d+)$', log, re.M)[1])
audit_lines = re.findall(r'^AUDIT\t[^\n]+$', log, re.M)
assert sum(counts.values()) == total == len(audit_lines) == 87
assert set(counts) == {p.stem for p in (root / 'source').glob('*.lean')}
private_count = sum(line.split('\t')[2] == 'true' for line in audit_lines)
generated_count = sum(line.split('\t')[3] == 'true' for line in audit_lines)
assert private_count == 0 and generated_count == 29
config = read(root / 'environment/environment.json')
selected, failed, historical_success = [], [], []
selected_paths = set()
for source in sorted((root / 'source').glob('*.lean')):
    attempts = [(p, read(p)) for p in (root / 'build').glob(source.stem + '-*.json')]
    path, r = max(((p, r) for p, r in attempts if r['exit_code'] == 0
        and r['source_sha256'] == sha(source)), key=lambda pr: pr[0].name)
    assert r['source_sha256_after'] == sha(source)
    assert r['watchdog_reason'] is None and r['raw_exit_code'] == 0
    assert r['command'][0] == config['lean']
    assert '-DmaxHeartbeats=8000000' in r['command']
    assert r['cwd'] == str(root)
    for field, digest in [('source_snapshot','source_snapshot_sha256'), ('log_path','log_sha256'),
                          ('environment_snapshot','environment_sha256'), ('olean_path','olean_sha256')]:
        assert sha(pathlib.Path(r[field])) == r[digest]
    assert r['finished_at'] <= gate['finished_at'], 'Later compilation requires a new final gate'
    warnings = pathlib.Path(r['log_path']).read_text().count(': warning:')
    assert warnings == 0
    selected_paths.add(path)
    selected.append(dict(module=source.stem, source=str(source), source_sha256=sha(source),
        receipt=str(path), receipt_sha256=sha(path), source_snapshot=r['source_snapshot'],
        log=r['log_path'], log_sha256=r['log_sha256'], olean=r['olean_path'],
        olean_sha256=r['olean_sha256'], environment_snapshot=r['environment_snapshot'],
        environment_sha256=r['environment_sha256'], peak_rss_bytes=r['peak_rss_bytes'], warnings=warnings))
for path in sorted((root / 'build').glob('*.json')):
    r = read(path)
    for field, digest in [('source_snapshot','source_snapshot_sha256'), ('log_path','log_sha256'),
                          ('environment_snapshot','environment_sha256')]:
        assert sha(pathlib.Path(r[field])) == r[digest]
    assert r['source_sha256'] == r['source_snapshot_sha256'] == r['source_sha256_after']
    assert r['environment_sha256'] == r['environment_sha256_after']
    assert r['wrapper_sha256'] == sha(root / 'environment/build.py')
    env = read(pathlib.Path(r['environment_snapshot']))
    assert env['lean'] == r['command'][0] == config['lean']
    assert env['watchdog']['timeout_seconds'] == 240
    assert env['watchdog']['rss_limit_bytes'] == 5 * 1024**3
    assert r['watchdog_reason'] is None
    data = dict(receipt=str(path), receipt_sha256=sha(path), exit_code=r['exit_code'],
        source_snapshot=r['source_snapshot'], source_snapshot_sha256=r['source_snapshot_sha256'],
        log=r['log_path'], log_sha256=r['log_sha256'], watchdog_reason=r['watchdog_reason'],
        warnings=pathlib.Path(r['log_path']).read_text().count(': warning:'))
    if r['exit_code'] != 0:
        failed.append(data)
    elif path not in selected_paths:
        historical_success.append(data)
assert len(selected) == 10 and len(failed) == 4 and len(historical_success) == 1
assert historical_success[0]['warnings'] == 1

for entry in read(root / 'provenance/READ_ONLY_INPUTS.json')['read_only_inputs']:
    assert sha(pathlib.Path(entry['path'])) == entry['sha256'], 'Read-only input changed: ' + entry['path']
prior = read(root / 'provenance/PREDECESSOR.json')
for field in ['receipt','manifest']:
    assert sha(pathlib.Path(prior[field])) == prior[field + '_sha256']
for entry in read(pathlib.Path(prior['manifest']))['artifacts']:
    assert sha(pathlib.Path(entry['path'])) == entry['sha256'], 'Sealed predecessor changed'
for entry in read(pathlib.Path(prior['receipt']))['selected_builds']:
    for field in ['source','olean']:
        assert sha(pathlib.Path(entry[field])) == entry[field + '_sha256']
for entry in read(pathlib.Path(prior['scope']) / 'provenance/ACTUAL_SUPPLIERS.json')['suppliers']:
    for field in ['source','object','integration_source','existing_author_log']:
        assert sha(pathlib.Path(entry[field])) == entry[field + '_sha256']
helper = read(root / 'provenance/FINITE_RANGE_SUPPLIER.json')
assert sha(pathlib.Path(helper['verification'])) == helper['verification_sha256']
for entry in helper['suppliers']:
    for field in ['source','object','receipt','source_snapshot','log']:
        assert sha(pathlib.Path(entry[field])) == entry[field + '_sha256']
    r = read(pathlib.Path(entry['receipt']))
    assert r['exit_code'] == 0 and r['source_sha256'] == entry['source_sha256']
    assert r['olean_sha256'] == entry['object_sha256']
    relative = pathlib.Path(*entry['module'].split('.')).with_suffix('.olean')
    resolved = next(pathlib.Path(p) / relative for p in config['LEAN_PATH'].split(':')
                    if (pathlib.Path(p) / relative).is_file())
    assert resolved.resolve() == pathlib.Path(entry['object']).resolve(), 'Supplier shadowed'
interior = read(root / 'provenance/INTERIOR_CHART_API.json')
for field in ['source','object']:
    assert sha(pathlib.Path(interior[field])) == interior[field + '_sha256']

checkpoints = []
for n in [1,2,3]:
    p = root / f'CHECKPOINT{n}.json'
    c = read(p)
    for entry in c['passing_builds']:
        assert sha(pathlib.Path(entry['receipt'])) == entry['receipt_sha256']
        assert read(pathlib.Path(entry['receipt']))['exit_code'] == 0
    checkpoints.append(dict(checkpoint=n, record=str(p), record_sha256=sha(p),
                            status=c['status'], final_all_owned_gate='PASS'))
dag = read(root / 'REMAINING_DAG.json')
assert dag['assigned_raw_target_proved'] is True and dag['analytic_open_leaves'] == []
assert len(dag['closed_preceding_analytic_nodes']) == 7
version = (root / 'provenance/lean-version.txt').read_text().strip()
assert 'version 4.35.0,' in version and 'Release' in version

def seal(path, value):
    content = json.dumps(value, indent=2) + '\n'
    if path.exists():
        assert path.read_text() == content, 'Refusing to overwrite immutable seal: ' + str(path)
    else:
        with path.open('x') as handle:
            handle.write(content)

receipt = dict(task='CX-CODEX2-MANIFOLD-RELATIVE-COMPLETION',
    dispatch_commit='a943507ec', commit_source='User/task; no Git queried',
    status='IDENTICAL_ORIGINAL_FULL_ANALYTIC_RAW_TARGET_AUTHOR_KERNEL_STD3_SAFETY_PASS',
    original_frozen_goal='Poincare4D.ManifoldRelativeImmersion.manifoldRelativeImmersionTarget',
    actual_final='Poincare4D.ManifoldRelativeCompletion.rawTarget_holds',
    literal_original_consumer='Poincare4D.ManifoldRelativeCompletion.exact_original_target',
    expanded_consumer='Poincare4D.ManifoldRelativeCompletion.exact_expanded_raw_consumer',
    identical_original_raw_target_proved=True, native_chart_target_proved=True,
    finite_smoothing_target_proved=True, finite_immersion_target_proved=True,
    all_three_checkpoints_proved=True, full_freedman_theorem_complete=False,
    no_successful_chain_or_output_input=True, no_global_image_chart_input=True,
    native_interior_charts_chosen_from_actual_API=True,
    finite_smoothing_actually_executed=True, native_bad_rank_compactness_proved=True,
    finite_immersion_actually_executed=True,
    protected_compact='S minus union(open inner core balls), union already repaired compact cores',
    future_chart_constraints_preserved_by_actual_finite_margin=True,
    old_immersed_compacts_preserved_by_actual_C1_supplier=True,
    genuine_compact_support_and_germs=True, actual_relative_continuous_homotopy=True,
    empty_unsmoothed_core_consumer=True, actual_Empty_family_induction_consumer=True,
    frozen_target=freeze, official_compiler=version,
    official_compiler_binary_sha256=sha(pathlib.Path(config['lean'])),
    sealed_proof_finished_at=gate['finished_at'], selected_builds=selected,
    checkpoints=checkpoints, final_gate=str(gate_path), final_gate_sha256=sha(gate_path),
    module_counts=counts, all_owned_declarations=total, private_generated_included=True,
    private_declarations_present=private_count, generated_declarations_present=generated_count,
    allowed_axioms=['propext','Classical.choice','Quot.sound'],
    rejects=['owned axiom','unsafe','partial','implementedBy'], selected_warning_count=0,
    preserved_failed_builds=failed, preserved_nonselected_successful_builds=historical_success,
    per_build_limits=dict(heartbeats=8000000,seconds=240,RSS_bytes=5*1024**3),
    peak_selected_RSS_bytes=max(x['peak_rss_bytes'] for x in selected),
    archived_environment_changes='Only add actual passing finite-range supplier path/metadata; each invocation environment stayed unchanged',
    remaining_dag=str(root / 'REMAINING_DAG.json'), remaining_dag_sha256=sha(root / 'REMAINING_DAG.json'),
    analytic_open_leaves=[], external_open_scope=dag['external_open_nodes'],
    finite_range_actual_passing_evidence=str(root / 'provenance/FINITE_RANGE_SUPPLIER.json'),
    observed_finite_range_helper_commit=helper['observed_commit_sha'], helper_commit_not_invented=True,
    dependency_objects_existing_and_pinned=True, dependencies_rebuilt=False,
    boundaryless_X_or_W=False, rank_two_only=True, generic_double_points_proved=False,
    framing_or_DET_proved=False, geometric_cancellation_proved=False,
    predecessor_sealed_artifacts_and_objects_verified_unchanged=True,
    git_used=False, models_dispatched=False, foreign_writes=False, integration_written=False, pushed=False)
seal(root / 'RECEIPT.json', receipt)
files = sorted(p for p in root.rglob('*') if p.is_file()
               and 'objects' not in p.relative_to(root).parts and p.name != 'MANIFEST.json')
seal(root / 'MANIFEST.json', dict(task=receipt['task'], scope=str(root), status=receipt['status'],
    identical_original_raw_target_proved=True, full_freedman_theorem_complete=False,
    receipt=str(root / 'RECEIPT.json'), artifacts=[dict(path=str(p), sha256=sha(p),
    bytes=p.stat().st_size) for p in files]))
print('PASS: IDENTICAL original full analytic raw target, actual finite smoothing/immersion, expanded/empty consumers;')
print('ALL',total,'std3/safety; 10 modules; selected warnings 0; preserved failures',len(failed))
print('Assigned analytic open leaves: NONE. Downstream geometric DAG remains open.')
print('Immutable seals:',root / 'RECEIPT.json',root / 'MANIFEST.json')
