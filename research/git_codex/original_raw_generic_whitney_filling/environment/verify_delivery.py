#!/usr/bin/env python3
"""Read-only evidence checks, then write this scope's verification and manifest.

Historical receipts bind their own archived environment. CP1/CP2 remain sealed
when the existing C3 normal-form object directory is added for CP3.
"""
import collections, datetime, hashlib, json, pathlib, re, subprocess

root = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
modules = [
    'OriginalRawGenericTarget', 'OriginalRawGenericCore',
    'RawOriginalGenericConsumer', 'ActualSuppliedGeometryConsumer',
    'OriginalRawConsumers', 'AuditOriginalRawGeneric',
    'OriginalRawNoTripleTarget', 'ProtectedNoTripleStep',
    'OriginalRawNoTripleCore', 'RawOriginalNoTripleConsumer',
    'OriginalNoTripleConsumers', 'AuditOriginalNoTriple',
    'IsolatedDoublePointTarget', 'ActualPairRepresentatives',
    'CompactTwoBranchExclusion', 'FiniteIsolatedDoublePoints',
    'OriginalRawIsolatedCore', 'RawOriginalIsolatedConsumer',
    'IsolatedOriginalConsumers', 'AuditIsolatedDoublePoints']
gates = {'AuditOriginalRawGeneric', 'AuditOriginalNoTriple', 'AuditIsolatedDoublePoints'}
assert {p.stem for p in (root / 'source').glob('*.lean')} == set(modules)
cfg = read(root / 'environment/environment.json')
attempts, finals, final_data = [], [], {}
all_data = {}
for module in modules:
    files = sorted((root / 'build').glob(module + '-*.json'))
    assert files, module
    all_data[module] = []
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
        all_data[module].append(r)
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
verifier_history = []
for file in sorted((root / 'build').glob('verify_delivery-*.receipt.txt')):
    r = read(file)
    assert sha(root / r['source_snapshot']) == r['source_sha256']
    assert sha(root / r['log']) == r['log_sha256']
    verifier_history.append(dict(receipt=str(file), receipt_sha256=sha(file), exit_code=r['exit_code']))
assert [r['exit_code'] for r in verifier_history] == [1, 0]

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

upgrade = read(root / 'environment/stage3-environment-upgrade.json')
oldcfg = read(root / 'environment/archive' / (upgrade['old_environment_sha256'] + '.json'))
newcfg = read(root / 'environment/archive' / (upgrade['new_environment_sha256'] + '.json'))
assert sha(root / 'environment/environment.json') == upgrade['new_environment_sha256']
oldpaths, newpaths = oldcfg['LEAN_PATH'].split(':'), newcfg['LEAN_PATH'].split(':')
added = upgrade['added_existing_objects']
assert added not in oldpaths and newpaths.count(added) == 1
assert [p for p in newpaths if p != added] == oldpaths
assert dict(oldcfg, LEAN_PATH=newcfg['LEAN_PATH'], actual_double_point_supplier_objects=added) == newcfg

specs = [
    ('target-freeze.json', 'OriginalRawGenericTarget', 'OriginalRawGenericCore',
     'originalRawGenericWhitneyFillingTarget', 'RawOriginalGenericConsumer', 'originalRawGenericConsumer'),
    ('no-triple-target-freeze.json', 'OriginalRawNoTripleTarget', 'ProtectedNoTripleStep',
     'originalRawNoTripleWhitneyFillingTarget', 'RawOriginalNoTripleConsumer', 'originalRawNoTripleConsumer'),
    ('isolated-target-freeze.json', 'IsolatedDoublePointTarget', 'ActualPairRepresentatives',
     'originalRawIsolatedWhitneyFillingTarget', 'RawOriginalIsolatedConsumer', 'originalRawIsolatedConsumer')]
raw_heads = []
for freeze_file, target_module, first_core, definition, consumer, theorem in specs:
    freeze = read(root / 'environment' / freeze_file)
    assert freeze['sha256'] == sha(pathlib.Path(freeze['path'])) == final_data[target_module]['source_sha256']
    first_success = next(r for r in all_data[target_module] if r['exit_code'] == 0)
    assert freeze['at'] < first_success['started_at']
    assert first_success['finished_at'] < all_data[first_core][0]['started_at']
    target = (root / 'source' / (target_module + '.lean')).read_text()
    raw = target.split('def ' + definition + ' : Prop :=', 1)[1].split('\nend Poincare4D', 1)[0]
    c = (root / 'source' / (consumer + '.lean')).read_text()
    c = c.split('theorem ' + theorem + ' :', 1)[1].split(':= ' + definition + '_holds', 1)[0]
    assert raw.split() == c.split(), consumer
    assert 'Boundaryless' not in raw
    raw_heads.append(raw.split('∃ (C : WholeCollar', 1)[0].split())
assert raw_heads[0] == raw_heads[1] == raw_heads[2]

refs = read(root / 'environment/reference-inputs.json')
assert len(refs) == 11
for rec in refs:
    for pk, hk in [('source', 'source_sha256'), ('olean', 'olean_sha256'), ('receipt', 'receipt_sha256')]:
        assert sha(pathlib.Path(rec[pk])) == rec[hk], (rec['module'], pk)
        assert sha(pathlib.Path(rec[pk + '_snapshot'])) == rec[hk], (rec['module'], pk)
    assert resolve(rec['module']) == pathlib.Path(rec['olean'])
    rr = read(pathlib.Path(rec['receipt_snapshot']))
    assert rr['exit_code'] == 0 and rr['source_sha256'] == rec['source_sha256']
    if 'olean_sha256' in rr:
        assert rr['olean_sha256'] == rec['olean_sha256']

prior_target = next(r for r in refs if r['module'] == 'EmbeddedGenericDiskTarget')
raw = pathlib.Path(prior_target['source_snapshot']).read_text().split(
    'def actualGenericDiskTarget : Prop :=', 1)[1].split('\nend Poincare4D', 1)[0]
raw = raw.replace('smallSource', "(planeCoordinates⁻¹'lens)")
c = (root / 'source/ActualSuppliedGeometryConsumer.lean').read_text().split(
    'theorem suppliedGeometryGenericConsumer :', 1)[1].split(
    ':= ActualEmbeddedCollarGenericDisk.actualGenericDiskFinal', 1)[0]
assert raw.split() == c.split()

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
assert len(previous_files) == previous['files_verified'] == 154
for rel, want in previous_files.items():
    assert sha(pathlib.Path(previous['scope']) / rel) == want, rel
task = read(root / 'environment/task.json')
continuation = read(root / 'environment/continuation.json')
assert sha(pathlib.Path(task['task'])) == task['sha256']
assert sha(pathlib.Path(continuation['path'])) == continuation['sha256']
pathfix = read(root / 'environment/finite-refinement-path-fix.json')
assert sha(pathlib.Path(pathfix['object'])) == pathfix['sha256']
assert resolve('DifferentialGeometry.Topology.Compactness.FiniteRefinement') == pathlib.Path(pathfix['object'])

gate = final_data['AuditIsolatedDoublePoints']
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
for g in gates - {'AuditIsolatedDoublePoints'}:
    assert f'\nGATE_IMPORTED\t{g}\t0\n' in log
assert '\nGATE_CURRENT\tAuditIsolatedDoublePoints\t0\n' in log
assert '\nSTD3\t#[propext, Classical.choice, Quot.sound]\n' in log
assert checkpoint_counts == [7, 16, len(names)] == [7, 16, 76]
tool = read(root / 'environment/toolchain.json')
current_version = subprocess.run([cfg['lean'], '--version'], capture_output=True, text=True, check=True).stdout
assert tool['exit_code'] == 0 and current_version == tool['stdout']
assert '4.35.0,' in current_version and 'Release' in current_version
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in current_version
assert tool['lean_sha256'] == sha(pathlib.Path(cfg['lean']))

result = dict(
    status='AUTHOR_COMPILED_ORIGINAL_RAW_GENERIC_NO_TRIPLE_ISOLATED_FILLING_STD3_SAFETY_PASS',
    verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    final_receipts=finals, all_attempts=attempts, checkpoint_counts=checkpoint_counts,
    preserved_verifier_history=verifier_history,
    audited_declarations=len(names), module_counts=dict(counts),
    private_declarations=private, generated_declarations=generated,
    allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
    unsafe_partial_implementedBy_owned_axioms=False,
    peak_rss_bytes=max(r['peak_rss_bytes'] for r in attempts),
    failed_attempts=[r for r in attempts if r['exit_code'] != 0],
    locally_recorded_lean_watchdog_kills=[r for r in attempts if r['watchdog_reason']],
    reported_host_bounded_stop_preserved_by_same_session_continuation=True,
    all_three_frozen_targets_unchanged=True, expanded_raw_consumers_exact=True,
    supplied_geometry_consumer_exact=True, original_raw_input_prefixes_identical=True,
    historical_environments_archived_and_bound=True, stage3_adds_only_existing_C3_objects=True,
    predecessor_manifest_unchanged=True, predecessor_files_verified=154,
    actual_source_bound_supplier_modules_verified=len(refs),
    final='Poincare4D.OriginalRawGenericWhitneyFilling.originalRawIsolatedFinal',
    original_WholeCollar_and_F_and_open_agreement_produced=True,
    raw_collar_interiorF_protected_injection_genericity_noTriple_packet_inputs=False,
    actual_relative_no_triple_supplier_used=True, actual_U_derived_from_same_embedded_collar=True,
    native_self_transversality_and_finite_actual_pairs_swap_images=True,
    actual_finite_swap_representatives_and_target_image_bijection=True,
    actual_same_map_normal_forms_and_pairwise_disjoint_target_neighborhoods=True,
    compact_no_hidden_sheet_on_entire_actual_source=True,
    all_self_pair_source_points_in_source_interior_proved=False,
    exact_original_edge_parametrizations=True,
    homotopy_starts_at_actual_produced_F=True,
    homotopy_from_original_D_comparison_claimed=False,
    homotopy_fixed_on_OPEN_whole_frontier_neighborhood=True,
    topological_E_used_as_smooth_source_comparison=False, ambient_Boundaryless_assumption=False,
    framing_embedded_disjoint_disk_DET_moves_cancellation_or_original_theorem_proved=False,
    remaining_dag=[
        'Separate protected boundary-curve avoidance to put every actual self-pair source in source interior',
        'Prescribed Whitney framing and embedded/disjoint Whitney disks; DET and sheet clearing',
        'Whitney moves and geometric handle cancellation/M3',
        'Same-W product construction and the original Freedman theorem'],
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
