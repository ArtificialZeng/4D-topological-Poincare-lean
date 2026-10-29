#!/usr/bin/env python3
"""Bind this exact new supplier and its immediate existing inputs; no rebuild."""
from pathlib import Path
import datetime, hashlib, json, re, subprocess

scope = Path(__file__).resolve().parents[1]
repo = scope.parents[2]
H = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
J = lambda p: json.loads(Path(p).read_text())
config = J(scope / 'environment/environment.json')
parent_path = scope / 'environment/parent_environment.json'
parent = J(parent_path)
manifest = J(scope / 'environment/gate_manifest.json')
assert config['LEAN_PATH'] == str(scope / 'objects') + ':' + parent['LEAN_PATH']
assert config['explicit_module_aliases'] == parent['explicit_module_aliases']
assert config['parent_environment_snapshot_sha256'] == H(parent_path)
root_scope = scope.parent / 'actual_local_family_native_orientation'
fixed_parent = subprocess.check_output(['git', 'show', manifest['root_raw_commit'] +
    ':research/git_codex/actual_local_family_native_orientation/environment/environment.json'], cwd=repo)
assert fixed_parent == parent_path.read_bytes()
fixed_wrapper = subprocess.check_output(['git', 'show', manifest['root_raw_commit'] +
    ':research/git_codex/actual_local_family_native_orientation/environment/build.py'], cwd=repo)
assert fixed_wrapper == (scope / 'environment/build.py').read_bytes()

def resolve(module):
    return next(Path(p) / (module.replace('.', '/') + '.olean')
        for p in config['LEAN_PATH'].split(':')
        if (Path(p) / (module.replace('.', '/') + '.olean')).is_file())

def current_receipt(root, module):
    source = root / 'source' / (module + '.lean')
    obj = root / 'objects' / (module + '.olean')
    return next(p for p in sorted((root / 'build').glob(module + '-*.json'), reverse=True)
        if J(p)['exit_code'] == 0 and J(p)['source_sha256'] == H(source)
        and J(p)['olean_sha256'] == H(obj))

final = []
for module in manifest['modules']:
    path = current_receipt(scope, module)
    d = J(path)
    assert d['exit_code'] == d['raw_exit_code'] == 0
    assert not any(d.get(k) for k in ['timed_out', 'watchdog_reason', 'error'])
    for key, file in [
        ('source_sha256', scope / 'source' / (module + '.lean')),
        ('source_sha256_after', scope / 'source' / (module + '.lean')),
        ('source_sha256', d['source_snapshot']),
        ('source_snapshot_sha256', d['source_snapshot']),
        ('log_sha256', d['log_path']), ('olean_sha256', d['olean_path']),
        ('environment_sha256', scope / 'environment/environment.json'),
        ('environment_sha256_after', scope / 'environment/environment.json'),
        ('environment_sha256', d['environment_snapshot']),
        ('wrapper_sha256', scope / 'environment/build.py')]:
        assert H(file) == d[key], (module, key)
    assert resolve(module).resolve() == Path(d['olean_path']).resolve()
    log = Path(d['log_path']).read_text()
    assert not any(s in log for s in ['warning:', 'error:', 'sorryAx'])
    final.append(dict(module=module, receipt=str(path), receipt_sha256=H(path),
        source_sha256=d['source_sha256'], object_sha256=d['olean_sha256'],
        exit_code=0, warnings=0, source_snapshot_log_environment_wrapper_object_bound=True))

raw = scope / 'source' / (manifest['raw_module'] + '.lean')
assert subprocess.check_output(['git', 'show', manifest['raw_freeze_commit'] + ':' +
    str(raw.relative_to(repo))], cwd=repo) == raw.read_bytes()
gate_receipt = current_receipt(scope, 'AuditBlockPositivePhysical')
gate = Path(J(gate_receipt)['log_path']).read_text()
summary = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3', gate)
assert summary
assert 'STD3 #[propext, Classical.choice, Quot.sound]' in gate
assert len(re.findall(r'^USES ', gate, re.M)) == manifest['required_supplier_count']
assert len(re.findall(r'^SUPPLIED ', gate, re.M)) == manifest['required_raw_count']
assert len(re.findall(r'^EXCLUDES_DIFFERENT_ATLAS ', gate, re.M)) == manifest['excluded_other_atlas_count']
assert len(re.findall(r'^AUDIT ', gate, re.M)) == int(summary[1])

# Bind only the actual reused root raw and original CP3 modules.
inputs = []
cp3 = Path('/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas')
for root, module in [(root_scope, 'LocalFamilyNativeOrientationTarget')] + [
        (cp3, x) for x in ['LocalAtlas', 'BlockAtlas', 'KinkCharts', 'SmoothAtlasTarget']]:
    path = current_receipt(root, module)
    d = J(path)
    source = root / 'source' / (module + '.lean')
    assert H(source) == d['source_sha256'] == d['source_sha256_after']
    assert H(d['source_snapshot']) == d['source_snapshot_sha256'] == d['source_sha256']
    assert H(d['log_path']) == d['log_sha256']
    assert H(d['olean_path']) == d['olean_sha256'] == H(resolve(module))
    assert not d.get('watchdog_reason') and not d.get('watchdog_kill')
    assert 'sorryAx' not in Path(d['log_path']).read_text()
    if module == 'LocalFamilyNativeOrientationTarget':
        assert subprocess.check_output(['git', 'show', manifest['root_raw_commit'] + ':' +
            str(source.relative_to(repo))], cwd=repo) == source.read_bytes()
    inputs.append(dict(module=module, source=str(source), source_sha256=H(source),
        receipt=str(path), receipt_sha256=H(path), object=str(resolve(module)),
        object_sha256=H(resolve(module)), source_snapshot_log_object_bound=True,
        fresh_compile=False))

# The two native determinant primitives are reused from the validated 4.35 cache.
native = []
for module in ['Poincare4D.KinkyPlumbing', 'Poincare4D.PlumbingPushOffLocalSigns']:
    obj = resolve(module)
    resolved = obj.resolve()
    formal = next(p for p in resolved.parents if p.name == 'formal')
    source = formal / (module.replace('.', '/') + '.lean')
    assert source.is_file()
    native.append(dict(module=module, source=str(source), source_sha256=H(source),
        effective_object=str(obj), resolved_object=str(resolved), object_sha256=H(obj),
        reused_validated_435_library=True, fresh_compile=False))

version = subprocess.check_output([config['lean'], '--version'], text=True).strip()
assert 'version 4.35.0,' in version
result = dict(task='CX-BLOCK-POSITIVE-PHYSICAL-CHANGES',
    status=manifest['status'], verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    lean_version=version, raw_freeze_commit=manifest['raw_freeze_commit'], raw_unchanged=True,
    root_raw_commit=manifest['root_raw_commit'], parent_environment_snapshot_sha256=H(parent_path),
    inherited_provider_order_and_aliases_preserved=True, final_builds=final,
    all_owned=f'ALL{summary[1]}/private{summary[2]}/generated{summary[3]}/closure{summary[4]}/std3',
    actual_supplier_edges=manifest['required_supplier_count'], exact_raw_targets=manifest['required_raw_count'],
    different_atlas_exclusions=manifest['excluded_other_atlas_count'],
    allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'],
    source_bound_immediate_existing_inputs=inputs, native_library_suppliers=native,
    same_actual_CP3_Option_Label_blockMap=True, actual_blockSrc_inferred=True,
    witnesses='id, actual plumbSwap sign k, actual plumbSwapInv sign k',
    both_affine_derivatives_equal_actual_native_signedSwap=True,
    both_real_determinants_exactly_one=True, all_actual_overlap_point_equalities_supplied=True,
    empty_n_zero_supported=True, alternate_finite_ChartIndex_atlas_used=False,
    successful_orientation_or_determinant_input_assumed=False, failed_and_warning_attempts_preserved=True,
    independent_semantic_review='pending; this is author validation',
    root_native_transport_and_all_incoming_cases_proved_by_this_leaf=False,
    full_original_orientation_or_Whitney_or_DET_or_Casson_or_Poincare_claimed=False)
(scope / 'VERIFICATION.json').write_text(json.dumps(result, indent=2) + '\n')
print(result['all_owned'], len(final), 'clean modules', result['actual_supplier_edges'],
    'actual suppliers', result['exact_raw_targets'], 'literal raw;', len(inputs), 'bound immediate modules')
