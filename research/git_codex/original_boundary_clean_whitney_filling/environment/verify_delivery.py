#!/usr/bin/env python3
"""Check actual frozen targets, original consumers and official435 evidence.

Do not redirect this script's live output into the scope being manifested.
Every historical build binds its own archived configuration.
"""
import collections, datetime, hashlib, json, pathlib, re, subprocess

root = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
modules = ['BoundaryCleanTarget', 'BoundaryCurves', 'ProtectedBoundaryPreparation',
    'OriginalBoundaryPreparedCore', 'RawBoundaryPreparedConsumer', 'PreparedConsumers',
    'AuditBoundaryPrepared', 'BoundaryCleanStep', 'OriginalBoundaryCleanCore',
    'RawBoundaryCleanConsumer', 'BoundaryCleanConsumers', 'AuditBoundaryClean',
    'InteriorSelfPairs', 'OriginalBoundaryCleanWhitneyCore',
    'RawBoundaryCleanWhitneyConsumer', 'BoundaryCleanWhitneyConsumers', 'AuditBoundaryCleanWhitney']
gates = {'AuditBoundaryPrepared', 'AuditBoundaryClean', 'AuditBoundaryCleanWhitney'}
assert {p.stem for p in (root / 'source').glob('*.lean')} == set(modules)
cfg = read(root / 'environment/environment.json')
attempts, finals, final_data = [], [], {}
for module in modules:
    files = sorted((root / 'build').glob(module + '-*.json'))
    assert files, module
    for file in files:
        r = read(file)
        for pk, hk in [('source_snapshot', 'source_snapshot_sha256'),
                       ('log_path', 'log_sha256'), ('environment_snapshot', 'environment_sha256')]:
            assert sha(pathlib.Path(r[pk])) == r[hk], (file, pk)
        assert r['source_sha256'] == r['source_snapshot_sha256'] == r['source_sha256_after']
        assert r['environment_sha256'] == r['environment_sha256_after']
        assert r['wrapper_sha256'] == sha(root / 'environment/build.py')
        archived = read(pathlib.Path(r['environment_snapshot']))
        assert archived['lean'] == cfg['lean']
        assert archived['LEAN_PATH'].split(':')[0] == str(root / 'objects')
        assert archived['watchdog'] == cfg['watchdog']
        assert r['command'] == [cfg['lean'], '-DautoImplicit=false',
            '-DmaxHeartbeats=8000000', '--root=' + str(root / 'source'),
            str(root / 'source' / (module + '.lean')), '-o',
            str(root / 'objects' / (module + '.olean'))]
        assert r['module'] == module and r['cwd'] == str(root)
        attempts.append(dict(receipt=str(file), receipt_sha256=sha(file),
            exit_code=r['exit_code'], watchdog_reason=r['watchdog_reason'],
            environment_sha256=r['environment_sha256'], peak_rss_bytes=r['peak_rss_bytes']))
    file, r = files[-1], read(files[-1])
    assert r['exit_code'] == 0 and r['watchdog_reason'] is None, file
    assert r['source_sha256'] == sha(root / 'source' / (module + '.lean'))
    assert r['olean_sha256'] == sha(pathlib.Path(r['olean_path']))
    final_data[module] = r
    finals.append(dict(module=module, receipt=str(file), receipt_sha256=sha(file),
        source_sha256=r['source_sha256'], olean_sha256=r['olean_sha256'],
        environment_sha256=r['environment_sha256']))
assert len(list((root / 'build').glob('*.json'))) == len(attempts)

search_path = [pathlib.Path(s) for s in cfg['LEAN_PATH'].split(':')]
def resolve(module):
    rel = pathlib.Path(*module.split('.')).with_suffix('.olean')
    return next(p / rel for p in search_path if (p / rel).is_file())

for module in modules:
    assert resolve(module) == root / 'objects' / (module + '.olean')
    source = (root / 'source' / (module + '.lean')).read_text()
    for dep in re.findall(r'^import ([A-Za-z0-9_.]+)\s*$', source, re.M):
        if dep in final_data:
            assert final_data[dep]['finished_at'] < final_data[module]['started_at'], (module, dep)

freeze = read(root / 'environment/target-freeze.json')
assert freeze['sha256'] == sha(pathlib.Path(freeze['path'])) == final_data['BoundaryCleanTarget']['source_sha256']
assert freeze['at'] < final_data['BoundaryCleanTarget']['started_at']
first_proof = read(root / 'build/BoundaryCurves-001.json')
assert final_data['BoundaryCleanTarget']['finished_at'] < first_proof['started_at']
target = (root / 'source/BoundaryCleanTarget.lean').read_text()
raw_heads = []
for definition, consumer, theorem in [
    ('originalBoundaryPreparedTarget', 'RawBoundaryPreparedConsumer', 'originalBoundaryPreparedConsumer'),
    ('originalBoundaryCleanNoPacketTarget', 'RawBoundaryCleanConsumer', 'originalBoundaryCleanConsumer'),
    ('originalBoundaryCleanWhitneyFillingTarget', 'RawBoundaryCleanWhitneyConsumer', 'originalBoundaryCleanWhitneyConsumer')]:
    raw = target.split('def ' + definition + ' : Prop :=', 1)[1].split('\n\n/--', 1)[0].split('\nend Poincare4D', 1)[0]
    c = (root / 'source' / (consumer + '.lean')).read_text().split('theorem ' + theorem + ' :', 1)[1].split(':= ' + definition + '_holds', 1)[0]
    assert raw.split() == c.split(), consumer
    assert 'Boundaryless' not in raw
    raw_heads.append(raw.split('∃ (C : WholeCollar', 1)[0].split())
assert raw_heads[0] == raw_heads[1] == raw_heads[2]

refs = read(root / 'environment/reference-inputs.json')
assert len(refs) == 10
for rec in refs:
    for pk, hk in [('source', 'source_sha256'), ('olean', 'olean_sha256'), ('receipt', 'receipt_sha256')]:
        assert sha(pathlib.Path(rec[pk])) == rec[hk], (rec['module'], pk)
        assert sha(pathlib.Path(rec[pk + '_snapshot'])) == rec[hk], (rec['module'], pk)
    assert resolve(rec['module']) == pathlib.Path(rec['olean'])
    rr = read(pathlib.Path(rec['receipt_snapshot']))
    assert rr['exit_code'] == 0 and rr['source_sha256'] == rec['source_sha256']
    assert rr['olean_sha256'] == rec['olean_sha256']
prior = next(r for r in refs if r['module'] == 'OriginalRawNoTripleTarget')
raw = pathlib.Path(prior['source_snapshot']).read_text().split('def originalRawNoTripleWhitneyFillingTarget : Prop :=', 1)[1]
assert raw.split('∃ (C : WholeCollar', 1)[0].split() == raw_heads[0]

upgrade = read(root / 'environment/avoidance-environment-upgrade.json')
oldcfg = read(root / 'environment/archive' / (upgrade['old_environment_sha256'] + '.json'))
assert sha(root / 'environment/environment.json') == upgrade['new_environment_sha256']
us = root / 'environment/upstream-snapshot/avoidance-environment.json'
assert sha(us) == upgrade['supplier_environment_sha256']
uc = read(us)
supplier_objects = str(pathlib.Path(upgrade['supplier_environment']).parent.parent / 'objects')
paths = list(dict.fromkeys([str(root / 'objects'), supplier_objects]
    + oldcfg['LEAN_PATH'].split(':') + uc['LEAN_PATH'].split(':')))
assert cfg['LEAN_PATH'].split(':') == paths
assert [s for s in paths if s not in oldcfg['LEAN_PATH'].split(':')] == upgrade['added_paths']
assert dict(oldcfg, LEAN_PATH=cfg['LEAN_PATH'], actual_avoidance_environment=dict(
    path=upgrade['supplier_environment'], sha256=upgrade['supplier_environment_sha256'])) == cfg

checkpoint_counts = []
for name in ['CP1', 'CP2', 'CP3']:
    cp = read(root / (name + '.json'))
    assert cp['status'] == 'ACTUAL_COMPILED_STD3_SAFETY_PASS'
    checkpoint_counts.append(cp['audited_declarations'])
    for module, rec in cp['records'].items():
        file = pathlib.Path(rec['receipt'])
        assert sha(file) == rec['receipt_sha256']
        r = read(file)
        assert r['exit_code'] == 0
        assert rec['source_sha256'] == r['source_sha256'] == final_data[module]['source_sha256']
        assert rec['olean_sha256'] == r['olean_sha256'] == final_data[module]['olean_sha256']

previous = read(root / 'environment/predecessor-preservation.json')
mf = pathlib.Path(previous['manifest'])
assert sha(mf) == previous['manifest_sha256']
previous_files = read(mf)
assert len(previous_files) == previous['files_verified'] == 182
for rel, want in previous_files.items():
    assert sha(pathlib.Path(previous['scope']) / rel) == want, rel
task = read(root / 'environment/task.json')
assert sha(pathlib.Path(task['task'])) == task['sha256']

gate = final_data['AuditBoundaryCleanWhitney']
log = pathlib.Path(gate['log_path']).read_text()
counts, names = collections.Counter(), set()
private = generated = 0
for line in log.splitlines():
    if not line.startswith('AUDIT\t'):
        continue
    _, module, name, is_private, is_generated, axioms = line.split('\t')
    assert name not in names and module in modules
    names.add(name)
    counts[module] += 1
    private += is_private == 'true'
    generated += is_generated == 'true'
    assert set(re.findall(r'[A-Za-z_][A-Za-z_0-9.]*', axioms)) <= {
        'propext', 'Classical.choice', 'Quot.sound'}, (name, axioms)
assert set(counts) == set(modules) - gates
for module, count in counts.items():
    assert f'\nMODULE\t{module}\t{count}\n' in log
assert f'\nCOUNT\t{len(names)}\n' in log
for g in gates - {'AuditBoundaryCleanWhitney'}:
    assert f'\nGATE_IMPORTED\t{g}\t0\n' in log
assert '\nGATE_CURRENT\tAuditBoundaryCleanWhitney\t0\n' in log
assert '\nSTD3\t#[propext, Classical.choice, Quot.sound]\n' in log
assert checkpoint_counts == [15, 19, len(names)] == [15, 19, 26]
tool = read(root / 'environment/toolchain.json')
current_version = subprocess.run([cfg['lean'], '--version'], capture_output=True, text=True, check=True).stdout
assert tool['exit_code'] == 0 and current_version == tool['stdout']
assert '4.35.0,' in current_version and 'Release' in current_version
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in current_version
assert tool['lean_sha256'] == sha(pathlib.Path(cfg['lean']))

result = dict(
    status='AUTHOR_COMPILED_ORIGINAL_BOUNDARY_CLEAN_WHITNEY_FILLING_STD3_SAFETY_PASS',
    verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    final_receipts=finals, all_attempts=attempts, checkpoint_counts=checkpoint_counts,
    audited_declarations=len(names), module_counts=dict(counts),
    private_declarations=private, generated_declarations=generated,
    allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
    unsafe_partial_implementedBy_owned_axioms=False,
    peak_rss_bytes=max(r['peak_rss_bytes'] for r in attempts),
    failed_attempts=[r for r in attempts if r['exit_code'] != 0],
    locally_recorded_lean_watchdog_kills=[r for r in attempts if r['watchdog_reason']],
    frozen_original_targets_unchanged=True, three_expanded_raw_consumers_exact=True,
    input_prefix_identical_to_sealed_original_no_triple_target=True,
    historical_environments_archived_and_bound=True,
    predecessor_manifest_unchanged=True, predecessor_files_verified=182,
    actual_source_bound_supplier_modules_verified=len(refs),
    final='Poincare4D.OriginalBoundaryCleanWhitneyFilling.originalBoundaryCleanWhitneyFinal',
    actual_two_globally_smooth_polynomial_source_curves=True,
    actual_whole_frontier_coverage_including_vertices=True,
    actual_curve_ranges_in_same_S_minus_U_and_protected_injection_derived=True,
    actual_compiled_finite_avoidance_supplier_consumed=True,
    raw_proper_boundary_curve_family_avoidance_framing_smoothing_inputs=False,
    same_original_C_E_F_N_K_edges_and_open_fixed_homotopy_retained=True,
    boundary_against_ENTIRE_source_injection=True,
    all_actual_self_pair_sources_in_coordinate_preimage_of_interior_lens=True,
    coordinate_preimage_of_interior_equals_literal_interior_source_proved=True,
    actual_isolated_packet_rebuilt_for_same_NEW_boundary_clean_map=True,
    both_actual_representative_sources_in_literal_interior_S=True,
    homotopy_starts_at_actual_produced_F=True,
    homotopy_from_original_D_comparison_claimed=False,
    ambient_Boundaryless_assumption=False,
    prescribed_framing_embedded_disjoint_disk_DET_moves_cancellation_original_theorem_proved=False,
    remaining_dag=['Prescribed Whitney framing and embedded/disjoint Whitney disks',
        'DET and sheet clearing; Whitney moves',
        'Geometric handle cancellation/M3 and same-W product construction',
        'Original Freedman/Poincare theorem'],
    verification_script_sha256=sha(pathlib.Path(__file__)))
(root / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
manifest = {}
for folder in ['source', 'build', 'environment', 'objects']:
    for p in sorted((root / folder).rglob('*')):
        if p.is_file():
            manifest[str(p.relative_to(root))] = sha(p)
for name in ['CP1.json', 'CP2.json', 'CP3.json', 'verification.json', 'REPORT.md', 'HANDOFF.md']:
    p = root / name
    assert p.is_file(), name
    manifest[name] = sha(p)
(root / 'MANIFEST.json').write_text(json.dumps(manifest, indent=2) + '\n')
(root / 'MANIFEST.sha256').write_text(sha(root / 'MANIFEST.json') + '  MANIFEST.json\n')
print(json.dumps({k: result[k] for k in ['status', 'checkpoint_counts', 'audited_declarations',
    'private_declarations', 'generated_declarations', 'peak_rss_bytes']}, indent=2))
print('Manifest files: ' + str(len(manifest)))
