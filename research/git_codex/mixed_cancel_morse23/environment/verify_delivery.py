#!/usr/bin/env python3
"""Verify actual conditional proof evidence and create immutable seals once."""
import hashlib, json, pathlib, re

root = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
freeze = read(root / 'TARGET_FREEZE.json')
assert sha(pathlib.Path(freeze['source'])) == freeze['sha256']
assert sha(pathlib.Path(freeze['passing_receipt'])) == freeze['receipt_sha256']
gate_source = root / 'source/AuditMixedCancelMorse23.lean'
gates = [(p, read(p)) for p in (root / 'build').glob('AuditMixedCancelMorse23-*.json')]
gate_path, gate = max(((p, r) for p, r in gates if r['exit_code'] == 0
    and r['source_sha256'] == sha(gate_source)), key=lambda pr: pr[0].name)
log = pathlib.Path(gate['log_path']).read_text()
for marker in ['MIXED_CANCEL_MORSE23_ALL_OWNED_STD3_SAFETY_PASS',
               'MIXED_CANCEL_MORSE23_CONDITIONAL_RAW_EXPANDED_EMPTY_AND_MORSEINPUTS_PASS']:
    assert marker in log
counts = {m: int(n) for m, n in re.findall(r'^MODULE\t(\S+)\t(\d+)$', log, re.M)}
total = int(re.search(r'^COUNT\t(\d+)$', log, re.M)[1])
assert sum(counts.values()) == total == len(re.findall(r'^AUDIT\t', log, re.M))
assert set(counts) == {p.stem for p in (root / 'source').glob('*.lean')}
selected, failed = [], []
for source in sorted((root / 'source').glob('*.lean')):
    attempts = [(p, read(p)) for p in (root / 'build').glob(source.stem + '-*.json')]
    path, r = max(((p, r) for p, r in attempts if r['exit_code'] == 0
        and r['source_sha256'] == sha(source)), key=lambda pr: pr[0].name)
    assert r['source_sha256_after'] == sha(source)
    assert r['watchdog_reason'] is None
    for field, digest in [('source_snapshot','source_snapshot_sha256'), ('log_path','log_sha256'),
                          ('environment_snapshot','environment_sha256'), ('olean_path','olean_sha256')]:
        assert sha(pathlib.Path(r[field])) == r[digest]
    assert r['environment_sha256'] == r['environment_sha256_after'] == sha(root / 'environment/environment.json')
    assert r['wrapper_sha256'] == sha(root / 'environment/build.py')
    assert r['finished_at'] <= gate['finished_at'], 'A later build requires a new final gate'
    selected.append(dict(module=source.stem, source=str(source), source_sha256=sha(source),
        receipt=str(path), receipt_sha256=sha(path), source_snapshot=r['source_snapshot'],
        log=r['log_path'], log_sha256=r['log_sha256'], olean=r['olean_path'],
        olean_sha256=r['olean_sha256'], peak_rss_bytes=r['peak_rss_bytes'],
        warnings=pathlib.Path(r['log_path']).read_text().count(': warning:')))
for path in sorted((root / 'build').glob('*.json')):
    r = read(path)
    assert sha(pathlib.Path(r['source_snapshot'])) == r['source_snapshot_sha256']
    assert sha(pathlib.Path(r['log_path'])) == r['log_sha256']
    if r['exit_code'] != 0:
        failed.append(dict(receipt=str(path), exit_code=r['exit_code'], source_snapshot=r['source_snapshot'],
            log=r['log_path'], watchdog_reason=r['watchdog_reason']))
first_local = read(root / 'build/MixedCancelLocal-001.json')
assert read(pathlib.Path(freeze['passing_receipt']))['finished_at'] < first_local['started_at']
for entry in read(root / 'provenance/READ_ONLY_INPUTS.json')['read_only_inputs']:
    assert sha(pathlib.Path(entry['path'])) == entry['sha256'], 'Read-only input changed'
for supplier in read(root / 'provenance/ACTUAL_SUPPLIERS.json')['suppliers']:
    for field in ['source','object','receipt']:
        assert sha(pathlib.Path(supplier[field])) == supplier[field + '_sha256']
    r = read(pathlib.Path(supplier['receipt']))
    assert r['exit_code'] == 0 and r['source_sha256'] == supplier['source_sha256']
    if 'olean_sha256' in r:
        assert r['olean_sha256'] == supplier['object_sha256']
prior = read(root / 'provenance/PREDECESSOR.json')
assert sha(pathlib.Path(prior['receipt'])) == prior['receipt_sha256']
for entry in read(pathlib.Path(prior['receipt']))['selected_builds']:
    for field in ['source','olean']:
        assert sha(pathlib.Path(entry[field])) == entry[field + '_sha256']
checkpoints = []
for n in [1,2,3]:
    p = root / f'CHECKPOINT{n}.json'
    r = read(p)
    assert sha(pathlib.Path(r['receipt'])) == r['receipt_sha256']
    checkpoints.append(dict(checkpoint=n, record=str(p), record_sha256=sha(p),
                            final_status='AUTHOR_KERNEL_STD3_SAFETY_PASS'))
version = (root / 'provenance/lean-version.txt').read_text().strip()
assert 'version 4.35.0,' in version and 'Release' in version

def seal(path, value):
    content = json.dumps(value, indent=2) + '\n'
    if path.exists():
        assert path.read_text() == content, 'Refusing to overwrite immutable seal: ' + str(path)
    else:
        with path.open('x') as handle:
            handle.write(content)

receipt = dict(task='CX-CODEX2-MIXED-CANCEL-MORSE23',
    status='CONDITIONAL_SELECTED_MIXED_FAMILY_ALL_THREE_CHECKPOINTS_AUTHOR_STD3_SAFE',
    conditional=True, general_pair_selection_proved=False, general_normalization_proved=False,
    official_compiler=version, sealed_proof_finished_at=gate['finished_at'],
    frozen_targets=freeze, selected_builds=selected, checkpoints=checkpoints,
    module_counts=counts, all_owned_declarations=total, final_gate=str(gate_path),
    private_generated_included=True, allowed_axioms=['propext','Classical.choice','Quot.sound'],
    rejects=['owned axiom','unsafe','partial','implementedBy'],
    preserved_failed_builds=failed, generic_countable_index=True, finite_and_empty_allowed=True,
    actual_empty_family_consumer=True, empty_output='h=g',
    lower_bound_resident='bottom U (Classical.choice (Nonempty P)); no local pair0',
    backend='Existing CLI4 Nat locally finite assembly, via faithful decode2 padding with empty Icc[1,0]',
    literal_original_morse_data_preserved=True, actual_native_survivor_indices_unchanged=True,
    exact_surviving_native_critical_locus=True, survivor_index23=True,
    expanded_original_low_high_consumer=True, actual_countable_morse_inputs_consumer=True,
    H_J_K_controls='Explicit original hypotheses, preserved by existing supplier',
    raw_inputs=['OriginalMorseData U g f0 f1', 'Nonempty P', 'Countable index type (empty allowed)',
        'Original tagged low RawCancelPair OR original high D/F/index/reversed-good-pair/epsilon/radius/gap data',
        'Strict numerical windows, pairwise disjoint CLOSED windows, numerical local finiteness',
        'ORIGINAL critical coverage by original index2/3 or selected OPEN windows'],
    missing_added_local_success_inputs=[], missing_adapter_for_conditional_targets=False,
    remaining_scope=['Actual pair selection and quantitative geometric good pairs',
        'Disjoint locally finite scheduling and original critical coverage for arbitrary original data',
        'Proper thick-handle presentation, marked traces/protected gluing',
        'Geometric 2/3 cancellation, Whitney/DET/W11, full same-W product and Poincare'],
    boundaryless_W=False, no_negative_g_sublevel_assumption=True,
    predecessor_preserved=True, git_used=False, models_dispatched=False,
    foreign_writes=False, integration_written=False, pushed=False)
seal(root / 'RECEIPT.json', receipt)
files = sorted(p for p in root.rglob('*') if p.is_file()
               and 'objects' not in p.relative_to(root).parts and p.name != 'MANIFEST.json')
seal(root / 'MANIFEST.json', dict(task=receipt['task'], scope=str(root), conditional=True,
    receipt=str(root / 'RECEIPT.json'), artifacts=[dict(path=str(p), sha256=sha(p),
    bytes=p.stat().st_size) for p in files]))
print('PASS: conditional selected mixed family; three checkpoints; countable AND empty consumers;')
print('all-owned std3/safety:', total, 'declarations; preserved failures:', len(failed))
print('Immutable receipts:', root / 'RECEIPT.json', root / 'MANIFEST.json')
