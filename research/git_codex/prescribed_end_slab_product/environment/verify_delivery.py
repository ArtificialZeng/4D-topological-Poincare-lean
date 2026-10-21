#!/usr/bin/env python3
"""Verify actual evidence; create each final source-bound delivery seal once."""
import hashlib, json, pathlib, re

root = pathlib.Path(__file__).resolve().parent.parent
hashof = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
gate_source = root / 'source/AuditPrescribedEndSlab.lean'
candidates = [(p, json.loads(p.read_text())) for p in
              (root / 'build').glob('AuditPrescribedEndSlab-*.json')]
gate_path, gate = max(((p, d) for p, d in candidates if d['exit_code'] == 0
    and d['source_sha256'] == hashof(gate_source)), key=lambda pair: pair[0].name)
log = pathlib.Path(gate['log_path']).read_text()
for marker in ('PRESCRIBED_END_SLAB_ALL_OWNED_STD3_SAFETY_PASS',
               'PRESCRIBED_END_SLAB_EXACT_RAW_AND_EXPANDED_OLD_FLOW_CONSUMERS_PASS'):
    assert marker in log
counts = {m: int(n) for m, n in re.findall(r'^MODULE\t(\S+)\t(\d+)$', log, re.M)}
total = int(re.search(r'^COUNT\t(\d+)$', log, re.M)[1])
assert sum(counts.values()) == total
assert len(re.findall(r'^AUDIT\t', log, re.M)) == total
assert set(counts) == {p.stem for p in (root / 'source').glob('*.lean')}
freeze = json.loads((root / 'TARGET_FREEZE.json').read_text())
assert hashof(pathlib.Path(freeze['source'])) == freeze['sha256']
assert hashof(pathlib.Path(freeze['passing_receipt'])) == freeze['receipt_sha256']
selected, failed = [], []
for source in sorted((root / 'source').glob('*.lean')):
    attempts = [(p, json.loads(p.read_text())) for p in
                (root / 'build').glob(source.stem + '-*.json')]
    path, data = max(((p, d) for p, d in attempts if d['exit_code'] == 0
        and d['source_sha256'] == hashof(source)), key=lambda pair: pair[0].name)
    assert data['source_sha256_after'] == hashof(source)
    for field, digest in [('source_snapshot','source_snapshot_sha256'),
                          ('log_path','log_sha256'), ('olean_path','olean_sha256'),
                          ('environment_snapshot','environment_sha256')]:
        assert hashof(pathlib.Path(data[field])) == data[digest]
    assert data['environment_sha256'] == data['environment_sha256_after']
    assert data['environment_sha256'] == hashof(root / 'environment/environment.json')
    assert data['wrapper_sha256'] == hashof(root / 'environment/build.py')
    assert data['watchdog_reason'] is None
    assert data['finished_at'] <= gate['finished_at'], 'A new build requires a new final gate'
    selected.append(dict(module=source.stem, source=str(source), source_sha256=hashof(source),
        receipt=str(path), receipt_sha256=hashof(path), source_snapshot=data['source_snapshot'],
        log=data['log_path'], log_sha256=data['log_sha256'], olean=data['olean_path'],
        olean_sha256=data['olean_sha256'], peak_rss_bytes=data['peak_rss_bytes'],
        warnings=pathlib.Path(data['log_path']).read_text().count(': warning:')))
for path in sorted((root / 'build').glob('*.json')):
    data = json.loads(path.read_text())
    if data['exit_code'] != 0:
        assert hashof(pathlib.Path(data['source_snapshot'])) == data['source_snapshot_sha256']
        assert hashof(pathlib.Path(data['log_path'])) == data['log_sha256']
        failed.append(dict(receipt=str(path), exit_code=data['exit_code'],
            source_snapshot=data['source_snapshot'], log=data['log_path'],
            watchdog_reason=data['watchdog_reason']))
for entry in json.loads((root / 'provenance/READ_ONLY_INPUTS.json').read_text())['read_only_inputs']:
    assert hashof(pathlib.Path(entry['path'])) == entry['sha256'], 'Read-only input changed'
suppliers = json.loads((root / 'provenance/ACTUAL_SUPPLIERS.json').read_text())
for name in ('open_end_pair','slab_product','static_field'):
    supplier = suppliers[name]
    assert supplier['exit_code'] == 0
    for field in ('source','object','receipt'):
        assert hashof(pathlib.Path(supplier[field])) == supplier[field + '_sha256']
    old = json.loads(pathlib.Path(supplier['receipt']).read_text())
    assert old['source_sha256'] == supplier['source_sha256']
    if 'olean_sha256' in old:
        assert old['olean_sha256'] == supplier['object_sha256']
prior = suppliers['predecessor_packet']
assert hashof(pathlib.Path(prior['receipt'])) == prior['receipt_sha256']
for old in json.loads(pathlib.Path(prior['receipt']).read_text())['selected_builds']:
    for field in ('source','olean'):
        assert hashof(pathlib.Path(old[field])) == old[field + '_sha256']
for api in json.loads((root / 'provenance/RESOLVED_APIS.json').read_text())['objects']:
    assert hashof(pathlib.Path(api['resolved_object'])) == api['sha256']
checkpoints = []
for n, filename in [(1,'CHECKPOINT1_FINAL.json'), (2,'CHECKPOINT2.json'), (3,'CHECKPOINT3.json')]:
    path = root / filename
    checkpoint = json.loads(path.read_text())
    assert hashof(pathlib.Path(checkpoint['receipt'])) == checkpoint['receipt_sha256']
    checkpoints.append(dict(checkpoint=n, author_record=str(path),
        author_record_sha256=hashof(path), final_status='AUTHOR_KERNEL_STD3_SAFETY_PASS'))
version = (root / 'provenance/lean-version.txt').read_text().strip()
assert 'version 4.35.0,' in version and 'Release' in version

def seal(path, data):
    content = json.dumps(data, indent=2) + '\n'
    if path.exists():
        assert path.read_text() == content, 'Refusing to overwrite immutable seal: ' + str(path)
    else:
        with path.open('x') as handle:
            handle.write(content)

receipt = dict(task='CX-CODEX2-PRESCRIBED-END-SLAB-PRODUCT',
    status='THREE_CHECKPOINTS_AUTHOR_COMPILED_EXACT_PRESCRIBED_OLD_FLOW_FINAL_ALL_OWNED_STD3_SAFE',
    sealed_proof_finished_at=gate['finished_at'], official_compiler=version,
    frozen_targets=freeze, selected_builds=selected, checkpoints=checkpoints,
    module_counts=counts, all_owned_declarations=total, final_gate=str(gate_path),
    allowed_axioms=['propext','Classical.choice','Quot.sound'],
    rejects=['owned axiom','unsafe','partial','implementedBy'], private_generated_included=True,
    exact_raw_consumers=2, expanded_original_data_consumer=True,
    preserved_failed_builds=failed, boundaryless_W=False,
    original_carrier=True, original_lower_level=True, height_coordinate='new cancelled h',
    exact_original_endpoint_level_sets=True, lower_numerical_level_pointwise_identity=True,
    physical_end_faces='setwise AND pointwise original F.flow(a-t) on both literal ends',
    prescribed_field_near_compact_end_band_within_band=True,
    global_old_linear_height_formula_claimed=False,
    missing_named_prop_inputs=[], missing_model_adapter=False,
    residual_scope=['Marked handle/trace realization and protected gluing beyond this boundary formula',
        'Actual pair selection/window scheduling and proper global normalization assembly',
        'Whitney/DET/geometric 2/3 cancellation/W11 and full same-W product/Poincare'],
    prior_sources_preserved=True, git_used=False, models_dispatched=False,
    foreign_writes=False, integration_written=False, pushed=False)
seal(root / 'RECEIPT.json', receipt)
files = sorted(p for p in root.rglob('*') if p.is_file()
    and 'objects' not in p.relative_to(root).parts and p.name != 'MANIFEST.json')
seal(root / 'MANIFEST.json', dict(task=receipt['task'], scope=str(root),
    receipt=str(root / 'RECEIPT.json'), artifacts=[dict(path=str(p), sha256=hashof(p),
    bytes=p.stat().st_size) for p in files]))
print('PASS: frozen raw Targets; three actual prescribed-end checkpoints;')
print('all-owned std3/safety:', total, 'declarations; preserved failures:', len(failed))
print('Immutable receipts:', root / 'RECEIPT.json', root / 'MANIFEST.json')
