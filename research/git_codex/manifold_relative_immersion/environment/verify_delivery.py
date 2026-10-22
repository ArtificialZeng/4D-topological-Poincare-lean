#!/usr/bin/env python3
"""Verify and immutably seal this PARTIAL proof packet; full raw target is open."""
import hashlib, json, pathlib, re

root = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
freeze = read(root / 'TARGET_FREEZE.json')
assert sha(pathlib.Path(freeze['source'])) == freeze['sha256']
assert sha(pathlib.Path(freeze['passing_receipt'])) == freeze['receipt_sha256']
target_pass = read(pathlib.Path(freeze['passing_receipt']))
assert target_pass['exit_code'] == 0
premature = read(root / freeze['failed_pre_freeze_import_attempt'])
assert premature['exit_code'] != 0
assert premature['finished_at'] < target_pass['finished_at']
first_substantive = read(root / 'build/ChartCoordinateExtension-002.json')
assert target_pass['finished_at'] < first_substantive['started_at']

gate_source = root / 'source/AuditManifoldRelativeImmersion.lean'
gates = [(p, read(p)) for p in (root / 'build').glob('AuditManifoldRelativeImmersion-*.json')]
gate_path, gate = max(((p, r) for p, r in gates if r['exit_code'] == 0
    and r['source_sha256'] == sha(gate_source)), key=lambda pr: pr[0].name)
log = pathlib.Path(gate['log_path']).read_text()
for marker in ['MANIFOLD_RELATIVE_IMMERSION_ALL_OWNED_STD3_SAFETY_PASS',
               'MANIFOLD_RELATIVE_IMMERSION_LOCAL_CP1_NATIVE_COVER_CONSUMERS_PASS',
               'FULL_RAW_MANIFOLD_RELATIVE_IMMERSION_TARGET_REMAINS_OPEN']:
    assert marker in log
counts = {m: int(n) for m, n in re.findall(r'^MODULE\t(\S+)\t(\d+)$', log, re.M)}
total = int(re.search(r'^COUNT\t(\d+)$', log, re.M)[1])
audit_lines = re.findall(r'^AUDIT\t[^\n]+$', log, re.M)
assert sum(counts.values()) == total == len(audit_lines) == 56
assert set(counts) == {p.stem for p in (root / 'source').glob('*.lean')}
private_count = sum(line.split('\t')[2] == 'true' for line in audit_lines)
generated_count = sum(line.split('\t')[3] == 'true' for line in audit_lines)
config = read(root / 'environment/environment.json')
assert config['watchdog']['timeout_seconds'] == 240
assert config['watchdog']['rss_limit_bytes'] == 5 * 1024**3
selected, failed = [], []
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
    assert r['environment_sha256'] == r['environment_sha256_after'] == sha(root / 'environment/environment.json')
    assert r['wrapper_sha256'] == sha(root / 'environment/build.py')
    assert r['finished_at'] <= gate['finished_at'], 'A later build requires a fresh final gate'
    warnings = pathlib.Path(r['log_path']).read_text().count(': warning:')
    assert warnings == 0
    selected.append(dict(module=source.stem, source=str(source), source_sha256=sha(source),
        receipt=str(path), receipt_sha256=sha(path), source_snapshot=r['source_snapshot'],
        log=r['log_path'], log_sha256=r['log_sha256'], olean=r['olean_path'],
        olean_sha256=r['olean_sha256'], peak_rss_bytes=r['peak_rss_bytes'], warnings=warnings))
for path in sorted((root / 'build').glob('*.json')):
    r = read(path)
    assert sha(pathlib.Path(r['source_snapshot'])) == r['source_snapshot_sha256']
    assert sha(pathlib.Path(r['log_path'])) == r['log_sha256']
    assert sha(pathlib.Path(r['environment_snapshot'])) == r['environment_sha256']
    assert r['wrapper_sha256'] == sha(root / 'environment/build.py')
    if r['exit_code'] != 0:
        failed.append(dict(receipt=str(path), receipt_sha256=sha(path), exit_code=r['exit_code'],
            source_snapshot=r['source_snapshot'], source_snapshot_sha256=r['source_snapshot_sha256'],
            log=r['log_path'], log_sha256=r['log_sha256'], watchdog_reason=r['watchdog_reason']))
assert len(selected) == 12 and len(failed) == 9
for entry in read(root / 'provenance/READ_ONLY_INPUTS.json')['read_only_inputs']:
    assert sha(pathlib.Path(entry['path'])) == entry['sha256'], 'Read-only input changed'
for supplier in read(root / 'provenance/ACTUAL_SUPPLIERS.json')['suppliers']:
    for field in ['source','object','integration_source','existing_author_log']:
        assert sha(pathlib.Path(supplier[field])) == supplier[field + '_sha256']
    assert supplier['source_sha256'] == supplier['integration_source_sha256']
    relative = pathlib.Path(*supplier['module'].split('.')).with_suffix('.olean')
    resolved = next(pathlib.Path(p) / relative for p in config['LEAN_PATH'].split(':')
                    if (pathlib.Path(p) / relative).is_file())
    assert resolved.resolve() == pathlib.Path(supplier['object']).resolve(), 'Actual supplier shadowed'
checkpoints = []
for n in [1,2]:
    p = root / f'CHECKPOINT{n}.json'
    c = read(p)
    assert c['full_raw_target_proved'] is False
    assert c['gate'] == str(gate_path) and c['gate_sha256'] == sha(gate_path)
    if n == 1:
        assert sha(pathlib.Path(c['author_compile_receipt'])) == c['author_compile_receipt_sha256']
    checkpoints.append(dict(checkpoint=n, record=str(p), record_sha256=sha(p), status=c['status']))
dag = read(root / 'REMAINING_DAG.json')
assert dag['status'] == 'PARTIAL_FULL_RAW_TARGET_OPEN'
assert [x['id'] for x in dag['nodes'] if x['status'] == 'OPEN'] == ['N1','N3','N4','N5','N6','N7']
version = (root / 'provenance/lean-version.txt').read_text().strip()
assert 'version 4.35.0,' in version and 'Release' in version

def seal(path, value):
    content = json.dumps(value, indent=2) + '\n'
    if path.exists():
        assert path.read_text() == content, 'Refusing to overwrite immutable seal: ' + str(path)
    else:
        with path.open('x') as handle:
            handle.write(content)

receipt = dict(task='CX-CODEX2-MANIFOLD-RELATIVE-IMMERSION',
    status='PARTIAL_LOCAL_CP1_AND_NATIVE_SOURCE_COVER_STD3_SAFE_FULL_RAW_OPEN',
    full_raw_target_proved=False, CP1_proved=True, CP2_finite_analytic_induction_proved=False,
    CP3_full_final_proved=False, native_finite_source_cover_proved=True,
    partial_chart_smoothing_preserves_all_old_smooth_points=True,
    arbitrary_old_compact_immersion_preserved_by_actual_C1_supplier=True,
    genuine_compact_support_and_source_germs=True, genuine_relative_continuous_homotopy=True,
    real_chart_target_segment_range_control=True, interior_homotopy_control=True,
    actual_finite_homotopy_composition=True, zero_step_and_empty_modification_branch=True,
    expanded_local_raw_consumers=True, expanded_full_raw_final_consumer=False,
    frozen_target=freeze, premature_failed_import_before_freeze_preserved=True,
    official_compiler=version, official_compiler_binary_sha256=sha(pathlib.Path(config['lean'])),
    sealed_proof_finished_at=gate['finished_at'], selected_builds=selected,
    checkpoints=checkpoints, final_gate=str(gate_path), final_gate_sha256=sha(gate_path),
    module_counts=counts, all_owned_declarations=total, private_generated_included=True,
    private_declarations_present=private_count, generated_declarations_present=generated_count,
    allowed_axioms=['propext','Classical.choice','Quot.sound'],
    rejects=['owned axiom','unsafe','partial','implementedBy'],
    selected_warning_count=0, preserved_failed_builds=failed,
    per_build_limits=dict(heartbeats=8000000,seconds=240,RSS_bytes=5*1024**3),
    remaining_dag=str(root / 'REMAINING_DAG.json'), remaining_dag_sha256=sha(root / 'REMAINING_DAG.json'),
    remaining_analytic_targets=['nativeInteriorChartTarget','finiteManifoldSmoothingTarget',
        'finiteManifoldImmersionTarget','manifoldRelativeImmersionTarget'],
    missing_inputs_not_assumed=['Actual Euclidean chart choice from native atlas at interior points',
        'Quantitative preservation of all future chart-domain conditions',
        'Finite smoothing induction', 'Compact native rank-failure core and finite immersion induction'],
    external_geometric_scope=dag['external_geometric_inputs_not_closed'],
    dependency_objects_existing_and_pinned=True, structured_source_bound_dependency_receipt_invented=False,
    dependencies_rebuilt=False, boundaryless_X_or_W=False, rank_two_only=True,
    predecessor_sources_preserved=True, git_used=False, models_dispatched=False,
    foreign_writes=False, integration_written=False, pushed=False)
seal(root / 'RECEIPT.json', receipt)
files = sorted(p for p in root.rglob('*') if p.is_file()
               and 'objects' not in p.relative_to(root).parts and p.name != 'MANIFEST.json')
seal(root / 'MANIFEST.json', dict(task=receipt['task'], scope=str(root),
    status=receipt['status'], full_raw_target_proved=False,
    receipt=str(root / 'RECEIPT.json'), artifacts=[dict(path=str(p), sha256=sha(p),
    bytes=p.stat().st_size) for p in files]))
print('PASS: genuine LOCAL CP1, native finite SOURCE cover, actual relative homotopies;')
print('ALL',total,'std3/safety; selected warnings 0; preserved failures',len(failed))
print('OPEN: native interior Euclidean-chart construction and finite analytic inductions/full raw Final')
print('Immutable seals:',root / 'RECEIPT.json',root / 'MANIFEST.json')
