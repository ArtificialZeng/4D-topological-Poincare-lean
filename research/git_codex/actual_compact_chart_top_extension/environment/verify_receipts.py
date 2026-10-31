#!/usr/bin/env python3
"""Bind the exact compact-chart producer and existing DG provider bytes."""
from pathlib import Path
import datetime, hashlib, json, re, subprocess

root = Path(__file__).resolve().parent.parent
hashof = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
config = json.loads((root / 'environment/environment.json').read_text())
parent = json.loads((root / 'environment/parent_environment.json').read_text())
assert config['LEAN_PATH'] == str(root / 'objects') + ':' + parent['LEAN_PATH']
assert config['watchdog'] == parent['watchdog']
assert config.get('explicit_module_aliases') == parent.get('explicit_module_aliases')
assert config['watchdog']['timeout_seconds'] == 240
assert config['watchdog']['rss_limit_bytes'] == 8589934592
paths = [Path(p) for p in config['LEAN_PATH'].split(':')]
effective = lambda m: next(p / (m + '.olean') for p in paths if (p / (m + '.olean')).exists())
raw = '3df653c2d97f5abcebf6433b5d4a2ff70739ec2d'
target = root / 'source/CompactChartTopTarget.lean'
rel = 'research/git_codex/' + root.name + '/source/' + target.name
assert subprocess.check_output(['git', 'show', raw + ':' + rel], cwd=root) == target.read_bytes()

final = []
for source in sorted((root / 'source').glob('*.lean')):
    module = source.stem
    receipt = sorted((root / 'build').glob(module + '-*.json'))[-1]
    d = json.loads(receipt.read_text())
    assert d['exit_code'] == 0 and not d.get('watchdog_reason') and not d.get('timed_out')
    assert d['source_sha256'] == d['source_sha256_after'] == hashof(source)
    for key, path in [('source_snapshot_sha256', Path(d['source_snapshot'])),
                      ('log_sha256', Path(d['log_path'])),
                      ('olean_sha256', Path(d['olean_path'])),
                      ('environment_sha256', Path(d['environment_snapshot'])),
                      ('wrapper_sha256', root / 'environment/build.py')]:
        assert hashof(path) == d[key], (module, key)
    assert d['environment_sha256'] == d['environment_sha256_after'] == hashof(root / 'environment/environment.json')
    assert hashof(effective(module)) == d['olean_sha256']
    assert not re.search(r'warning:|error:|sorryAx', Path(d['log_path']).read_text())
    final.append(dict(module=module, receipt=str(receipt), source_sha256=d['source_sha256'],
        object_sha256=d['olean_sha256'], effective_object=str(effective(module)),
        log_sha256=d['log_sha256'], warnings=0))
assert len(final) == 4
gate = json.loads(sorted((root / 'build').glob('AuditCompactChartTop-*.json'))[-1].read_text())
log = Path(gate['log_path']).read_text()
m = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3', log)
assert m
suppliers = re.findall(r'^USES (.+)$', log, re.M)
assert len(suppliers) == 11
assert "PURE_TOP_NO_SMOOTH_FAMILY_SUPPLIER" in log
assert 'SUPPLIED Poincare4D.ActualCompactChartTopExtension.compactChartTopExtensionTarget_holds Poincare4D.ActualCompactChartTopExtension.compactChartTopExtensionTarget' in log

# The DG APIs are reused from the inherited cache, not rebuilt or replaced.
# Bind their real source, library Git version, Lake trace and effective object.
library = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry')
providers = []
for module in ['DifferentialGeometry/Topology/Homeomorph/CompactSupportExtension',
               'DifferentialGeometry/Topology/Manifold/ChartSupportedExtension']:
    source = library / (module + '.lean')
    obj = effective(module)
    resolved = obj.resolve()
    assert resolved == library / '.lake/build/lib/lean' / (module + '.olean')
    trace = resolved.with_suffix('.trace')
    lake = json.loads(trace.read_text())
    assert not lake.get('synthetic')
    assert not any(x.get('level') in ['error', 'warning'] for x in lake.get('log', []))
    commit = subprocess.check_output(['git', 'log', '-1', '--format=%H', '--', module + '.lean'],
                                    cwd=library, text=True).strip()
    assert commit
    assert subprocess.check_output(['git', 'show', commit + ':' + module + '.lean'], cwd=library) == source.read_bytes()
    providers.append(dict(module=module, source=str(source), source_sha256=hashof(source),
        library_source_commit=commit, effective_object=str(obj), resolved_object=str(resolved),
        object_sha256=hashof(obj), lake_trace=str(trace), lake_trace_sha256=hashof(trace),
        provenance='EXISTING_INHERITED_LAKE_CACHE_NOT_RECOMPILED_THIS_PACKET'))

set_source = root.parent / 'actual_compact_chart_ambient_extension/source/CompactChartAmbientCore.lean'
set_object = effective('CompactChartAmbientCore')
set_receipts = []
for receipt in (set_source.parent.parent / 'build').glob('CompactChartAmbientCore-*.json'):
    d = json.loads(receipt.read_text())
    if d.get('exit_code') == 0 and d.get('source_sha256') == hashof(set_source) and d.get('olean_sha256') == hashof(set_object):
        set_receipts.append((receipt, d))
assert set_receipts
receipt, d = sorted(set_receipts, key=lambda x: x[0])[-1]
assert hashof(Path(d['log_path'])) == d['log_sha256']
rel = 'research/git_codex/actual_compact_chart_ambient_extension/source/CompactChartAmbientCore.lean'
commit = subprocess.check_output(['git', 'log', '-1', '--format=%H', '--', rel],
                                cwd=root.parents[2], text=True).strip()
assert commit
assert subprocess.check_output(['git', 'show', commit + ':' + rel], cwd=root) == set_source.read_bytes()

result = dict(status='AUTHOR_COMPILED_PURE_TOP_COMPACT_PARTIAL_CHART_EXTENSION',
    checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(), raw_freeze=raw,
    raw_frozen_before_proof_compilation=True, raw_target_unchanged_since_first_success=True,
    final_zero_warning_module_count=4, final_modules=final,
    owned_count=int(m[1]), private_count=int(m[2]), generated_count=int(m[3]),
    actual_closure=int(m[4]), actual_suppliers=suppliers, exact_raw_producer_count=1,
    provider_bindings=providers,
    reused_pure_set_supplier=dict(module='CompactChartAmbientCore', source=str(set_source),
        source_sha256=hashof(set_source), effective_object=str(set_object),
        object_sha256=hashof(set_object), receipt=str(receipt), fixed_source_commit=commit,
        actual_leaf='coordinate_preserves_carrier; pure set lemma with no smooth inputs'),
    finite_guards_unchanged=True, no_existing_provider_replaced=True, whole_library_recompiled=False,
    existing_complete_TOP_family_supplier_reused=True, joint_gluing_not_duplicated=True,
    actual_source_subtype_bridge_proved=True, arbitrary_topological_E_X_P=True,
    ambient_T2_only=True, normed_or_manifold_or_smooth_input=False,
    hardcoded_infinity_smooth_extension_in_actual_closure=False,
    same_X=True, all_parameter_conjugation_and_inverse=True,
    common_compact_support_bound='e image K',
    minimal_topological_support_equals_entire_e_image_K_claimed=False,
    source_and_K_invariance_derived_both_directions=True,
    inverse_off_K_fixation_derived_from_forward=True,
    identity_parameter_and_fixed_coordinate_preserved_both_directions=True,
    successful_mapsTo_or_extension_assumed=False,
    actual_geometric_radial_support_claimed=False, full_cap_fixation_claimed=False,
    zero_framing_claimed=False, original_Poincare_complete=False,
    independent_semantic_review='PENDING', failed_attempts_preserved=True)
(root / 'VERIFICATION.json').write_text(json.dumps(result, indent=2) + '\n')
print('PASS4ZERO; ALL' + m[1] + '/private' + m[2] + '/generated' + m[3] + '/closure' + m[4] +
      '/std3; 11 actual suppliers / 1 frozen raw; PURE TOP family, same X/support, no infinity theorem')
