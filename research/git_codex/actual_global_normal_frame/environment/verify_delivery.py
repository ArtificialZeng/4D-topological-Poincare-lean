#!/usr/bin/env python3
"""Verify the actual four-checkpoint packet; then seal only this scope.

Run with stdout outside this scope (or return it directly to the terminal).
Dependency views reuse existing objects, split profiles and IR without rebuild.
"""
import collections, datetime, hashlib, json, pathlib, re, subprocess

root = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
modules = ['GlobalNormalFrameTarget', 'GlobalQuotientBasis', 'RawGlobalQuotientConsumer',
    'GlobalQuotientConsumers', 'AuditGlobalQuotient', 'QuotientChartContinuity',
    'GlobalChartCore', 'RawGlobalChartConsumer', 'GlobalChartConsumers', 'AuditGlobalChart',
    'GlobalNativeCore', 'RawGlobalNativeConsumer', 'GlobalNativeConsumers', 'AuditGlobalNative',
    'OriginalGlobalFrameTarget', 'ContractibleOriginalSource', 'OriginalGlobalFrameCore',
    'RawOriginalGlobalFrameConsumer', 'OriginalGlobalFrameConsumers', 'AuditOriginalGlobalFrame']
gates = {'AuditGlobalQuotient', 'AuditGlobalChart', 'AuditGlobalNative', 'AuditOriginalGlobalFrame'}
assert {p.stem for p in (root / 'source').glob('*.lean')} == set(modules)
cfgpath = root / 'environment/environment.json'
cfg, cfgsha = read(cfgpath), sha(cfgpath)
attempts, finals, final_data, all_data = [], [], {}, {}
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
        if r['exit_code'] == 0:
            assert r['environment_sha256'] == cfgsha
            assert archived['dependency_namespace_inventory_sha256'] == cfg['dependency_namespace_inventory_sha256']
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
        source_sha256=r['source_sha256'], olean_sha256=r['olean_sha256'], environment_sha256=r['environment_sha256']))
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
assert freeze['sha256'] == sha(pathlib.Path(freeze['path'])) == final_data['GlobalNormalFrameTarget']['source_sha256']
first_success = next(r for r in all_data['GlobalNormalFrameTarget'] if r['exit_code'] == 0)
assert freeze['at'] < first_success['started_at']
assert first_success['finished_at'] < all_data['GlobalQuotientBasis'][0]['started_at']
failed_text = pathlib.Path(all_data['GlobalNormalFrameTarget'][4]['source_snapshot']).read_text()
repaired_text = failed_text.replace('Basis (Fin 2)', 'Module.Basis (Fin 2)').replace(
    '(∀ z i, (Submodule.Quotient.mk (v i z)', '(∀ (z : S) (i : Fin 2), (Submodule.Quotient.mk (v i z)')
assert repaired_text == (root / 'source/GlobalNormalFrameTarget.lean').read_text()
assert sha(pathlib.Path(all_data['GlobalNormalFrameTarget'][0]['source_snapshot'])) == read(
    root / 'environment/target-freeze-001-unelaborated.json')['sha256']
ofreeze = read(root / 'environment/original-target-freeze.json')
assert ofreeze['sha256'] == sha(pathlib.Path(ofreeze['path'])) == final_data['OriginalGlobalFrameTarget']['source_sha256']
assert ofreeze['at'] < final_data['OriginalGlobalFrameTarget']['started_at']
assert final_data['OriginalGlobalFrameTarget']['finished_at'] < all_data['ContractibleOriginalSource'][0]['started_at']

def raw_type(module, definition):
    text = (root / 'source' / (module + '.lean')).read_text()
    return text.split('def ' + definition + ' : Prop :=', 1)[1].split('\n\ndef ', 1)[0].split('\nend Poincare4D', 1)[0]

heads = []
for module, definition, consumer, theorem in [
    ('GlobalNormalFrameTarget', 'globalQuotientBasisTarget', 'RawGlobalQuotientConsumer', 'rawGlobalQuotientConsumer'),
    ('GlobalNormalFrameTarget', 'globalChartContinuousBasisTarget', 'RawGlobalChartConsumer', 'rawGlobalChartConsumer'),
    ('GlobalNormalFrameTarget', 'globalNativeNormalFrameTarget', 'RawGlobalNativeConsumer', 'rawGlobalNativeConsumer'),
    ('OriginalGlobalFrameTarget', 'originalGlobalNormalFrameTarget', 'RawOriginalGlobalFrameConsumer', 'rawOriginalGlobalFrameConsumer')]:
    raw = raw_type(module, definition)
    c = (root / 'source' / (consumer + '.lean')).read_text().split('theorem ' + theorem + ' :', 1)[1].split(':= ' + definition + '_holds', 1)[0]
    assert raw.split() == c.split(), consumer
    assert 'Boundaryless' not in raw
    if module == 'GlobalNormalFrameTarget':
        heads.append(raw.split('∃ B : ActualNormalBundle', 1)[0].split())
assert heads[0] == heads[1] == heads[2]

refs = read(root / 'environment/reference-inputs.json')
assert len(refs) == 12
for rec in refs:
    for pk, hk in [('source', 'source_sha256'), ('olean', 'olean_sha256'), ('receipt', 'receipt_sha256')]:
        assert sha(pathlib.Path(rec[pk])) == rec[hk], (rec['module'], pk)
        assert sha(pathlib.Path(rec[pk + '_snapshot'])) == rec[hk], (rec['module'], pk)
    assert resolve(rec['module']).resolve() == pathlib.Path(rec['olean']).resolve()
    rr = read(pathlib.Path(rec['receipt_snapshot']))
    assert rr['exit_code'] == 0 and rr['source_sha256'] == rec['source_sha256']
    assert rr['olean_sha256'] == rec['olean_sha256']
prior = next(r for r in refs if r['module'] == 'BoundaryCleanTarget')
oldraw = pathlib.Path(prior['source_snapshot']).read_text().split(
    'def originalBoundaryCleanWhitneyFillingTarget : Prop :=', 1)[1].split('\nend Poincare4D', 1)[0]
newraw = raw_type('OriginalGlobalFrameTarget', 'originalGlobalNormalFrameTarget')
assert newraw.split('∃ (C : WholeCollar', 1)[0].split() == oldraw.split('∃ (C : WholeCollar', 1)[0].split()
erased = newraw.split("ContractibleSpace (planeCoordinates⁻¹'lens)", 1)[0] + '∃ K : Set Plane,' + newraw.split('∃ K : Set Plane,', 1)[1]
assert erased.split() == oldraw.split()

inventory = root / 'environment/dependency-namespace-merge.json'
assert sha(inventory) == cfg['dependency_namespace_inventory_sha256']
merge = read(inventory)
assert pathlib.Path(cfg['dependency_namespace_merge']) == root / 'dependency_objects'
assert len(merge['records']) == 23025
for rel, rec in merge['records'].items():
    link, obj = root / 'dependency_objects' / rel, pathlib.Path(rec['object'])
    assert link.is_symlink() and link.readlink() == obj, rel
    assert sha(link) == sha(obj) == rec['sha256'], rel
assert {str(p.relative_to(root / 'dependency_objects')) for p in (root / 'dependency_objects').rglob('*') if p.is_file()} == set(merge['records'])
for rec in cfg['supplier_environments']:
    assert sha(pathlib.Path(rec['snapshot'])) == rec['sha256']
history = read(root / 'environment/dependency-failure-history.json')
assert sha(pathlib.Path(history['initial_object_only_inventory'])) == history['initial_inventory_sha256']
assert sha(pathlib.Path(history['before_ir_inventory'])) == history['before_ir_inventory_sha256']

checkpoint_counts = []
for name in ['CP1', 'CP2', 'CP3', 'CP4']:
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
assert len(previous_files) == previous['files_verified'] == 142
for rel, want in previous_files.items():
    assert sha(pathlib.Path(previous['scope']) / rel) == want, rel
task = read(root / 'environment/task.json')
assert sha(pathlib.Path(task['task'])) == task['sha256']
continuation = read(root / 'environment/continuation.json')
assert sha(pathlib.Path(continuation['path'])) == continuation['sha256']
assert continuation['same_scope_and_session'] and continuation['continuation_budget_minutes'] == 10

gate = final_data['AuditOriginalGlobalFrame']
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
for g in gates - {'AuditOriginalGlobalFrame'}:
    assert f'\nGATE_IMPORTED\t{g}\t0\n' in log
assert '\nGATE_CURRENT\tAuditOriginalGlobalFrame\t0\n' in log
assert '\nSTD3\t#[propext, Classical.choice, Quot.sound]\n' in log
assert checkpoint_counts == [9, 14, 17, len(names)] == [9, 14, 17, 36]
tool = read(root / 'environment/toolchain.json')
version = subprocess.run([cfg['lean'], '--version'], capture_output=True, text=True, check=True).stdout
assert tool['exit_code'] == 0 and version == tool['stdout']
assert '4.35.0,' in version and 'Release' in version
assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
assert tool['lean_sha256'] == sha(pathlib.Path(cfg['lean']))

result = dict(
    status='AUTHOR_COMPILED_ACTUAL_GLOBAL_FREE_NATIVE_NORMAL_FRAME_AND_ORIGINAL_AD_CONSUMER_STD3_SAFETY_PASS',
    verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    final_receipts=finals, all_attempts=attempts, checkpoint_counts=checkpoint_counts,
    audited_declarations=len(names), module_counts=dict(counts),
    private_declarations=private, generated_declarations=generated,
    allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
    unsafe_partial_implementedBy_owned_axioms=False,
    peak_rss_bytes=max(r['peak_rss_bytes'] for r in attempts),
    failed_attempts=[r for r in attempts if r['exit_code'] != 0],
    locally_recorded_lean_watchdog_kills=[r for r in attempts if r['watchdog_reason']],
    reported_host_runtime_stop=continuation['reported_host_stop'],
    same_scope_finite_receipt_only_continuation=True,
    scope_host_commit_claimed=False,
    generic_target_namespace_subtype_annotation_repair_BEFORE_Core_recorded=True,
    elaborated_frozen_targets_unchanged=True, four_expanded_raw_consumers_exact=True,
    original_AD_prefix_identical_and_all_old_conclusions_token_preserved=True,
    all_successful_builds_bound_to_current_dependency_inventory=True,
    existing_dependency_artifacts_reused_without_rebuild=len(merge['records']),
    predecessor_manifest_unchanged=True, predecessor_files_verified=142,
    actual_source_bound_supplier_modules_verified=len(refs),
    generic_final='Poincare4D.ActualGlobalNormalFrame.globalNativeNormalFrameFinal',
    original_final='Poincare4D.ActualGlobalNormalFrame.originalGlobalNormalFrameFinal',
    literal_normal_quotient_coinduced_from_native_tangent_total_topology=True,
    actual_C3_normal_bundle_and_compact_contractible_real_LINEAR_producers_consumed=True,
    quotient_basis_sections_via_inverse_GLOBAL_linear_trivialization=True,
    actual_total_space_section_continuity=True,
    universal_actual_chart_continuity_from_local_trivialization_and_canonical_CLE_equality=True,
    actual_rank_only_native_section_lift_supplier_consumed=True,
    native_tangent_section_continuity_in_actual_pullback_total_topology=True,
    literal_quotient_classes_equal_real_Fin2_basis_at_every_source=True,
    original_AD_source_contractibility_derived_via_original_E_and_convex_disk=True,
    original_AD_contractibility_bundle_frame_or_lift_raw_inputs=False,
    same_original_map_collar_homotopy_boundary_clean_and_isolated_packet_preserved=True,
    topological_E_used_as_smooth_source_map=False, ambient_Boundaryless_assumption=False,
    prescribed_Whitney_boundary_frame_extension_or_correction_proved=False,
    framed_embedded_DET_moves_cancellation_original_theorem_proved=False,
    remaining_dag=['Compatibility/extension/correction for the SPECIFIED Whitney boundary framing',
        'Embedded/disjoint Whitney disks; DET and sheet clearing',
        'Whitney moves, geometric handle cancellation/M3, same-W product',
        'Original Freedman/Poincare theorem'],
    verification_script_sha256=sha(pathlib.Path(__file__)))
(root / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
manifest = {}
for folder in ['source', 'build', 'environment', 'objects', 'dependency_objects']:
    for p in sorted((root / folder).rglob('*')):
        if p.is_file():
            manifest[str(p.relative_to(root))] = sha(p)
for name in ['CP1.json', 'CP2.json', 'CP3.json', 'CP4.json', 'verification.json', 'REPORT.md', 'HANDOFF.md']:
    p = root / name
    assert p.is_file(), name
    manifest[name] = sha(p)
(root / 'MANIFEST.json').write_text(json.dumps(manifest, indent=2) + '\n')
(root / 'MANIFEST.sha256').write_text(sha(root / 'MANIFEST.json') + '  MANIFEST.json\n')
print(json.dumps({k: result[k] for k in ['status', 'checkpoint_counts', 'audited_declarations',
    'private_declarations', 'generated_declarations', 'peak_rss_bytes']}, indent=2))
print('Manifest files: ' + str(len(manifest)))
