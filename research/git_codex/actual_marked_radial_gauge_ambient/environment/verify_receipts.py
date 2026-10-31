#!/usr/bin/env python3
"""Exact original-only protected collar: receipts, same-witness body and real providers."""
from pathlib import Path
import datetime, hashlib, json, re, subprocess

root = Path(__file__).resolve().parent.parent
base = root.parent
hashof = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
config = json.loads((root / 'environment/environment.json').read_text())
parent = json.loads((root / 'environment/parent_environment.json').read_text())
prefixes = [root / 'objects']
assert config['LEAN_PATH'] == ':'.join(map(str, prefixes)) + ':' + parent['LEAN_PATH']
assert config['watchdog'] == parent['watchdog']
assert config.get('explicit_module_aliases') == parent.get('explicit_module_aliases')
assert config['watchdog']['timeout_seconds'] == 240
assert config['watchdog']['rss_limit_bytes'] == 8589934592
paths = [Path(p) for p in config['LEAN_PATH'].split(':')]
effective = lambda m: next(p / (m + '.olean') for p in paths if (p / (m + '.olean')).exists())
for added in prefixes[1:]:
    for obj in added.glob('*.olean'):
        assert not any((Path(p) / obj.name).exists() for p in parent['LEAN_PATH'].split(':'))

raw = '02a832a7ace94e57761fa41ced9e683bcb836073'
target = root / 'source/MarkedGaugeAmbientTarget.lean'
relative = 'research/git_codex/' + root.name + '/source/' + target.name
assert subprocess.check_output(['git', 'show', raw + ':' + relative], cwd=root) == target.read_bytes()

def successful(source, obj):
    candidates = []
    for receipt in (source.parent.parent / 'build').glob(source.stem + '-*.json'):
        d = json.loads(receipt.read_text())
        if d.get('exit_code') == 0 and d.get('source_sha256') == hashof(source) and d.get('olean_sha256') == hashof(obj):
            candidates.append((receipt, d))
    assert candidates, (source, 'no exact successful source/object receipt')
    receipt, d = sorted(candidates, key=lambda x: x[0])[-1]
    assert d['source_sha256'] == d['source_sha256_after'] == hashof(source)
    for key, path in [('source_snapshot_sha256', Path(d['source_snapshot'])),
                      ('log_sha256', Path(d['log_path'])),
                      ('environment_sha256', Path(d['environment_snapshot']))]:
        assert hashof(path) == d[key]
    assert not d.get('watchdog_reason') and not d.get('timed_out')
    assert not re.search(r'warning:|error:|sorryAx', Path(d['log_path']).read_text())
    return receipt, d

final = []
for source in sorted((root / 'source').glob('*.lean')):
    module = source.stem
    receipt, d = successful(source, effective(module))
    assert hashof(root / 'environment/build.py') == d['wrapper_sha256']
    assert d['environment_sha256'] == d['environment_sha256_after'] == hashof(root / 'environment/environment.json')
    final.append(dict(module=module, receipt=str(receipt), source_sha256=d['source_sha256'],
        object_sha256=d['olean_sha256'], effective_object=str(effective(module)),
        log_sha256=d['log_sha256'], warnings=0))
assert len(final) == 4
gate = json.loads(sorted((root / 'build').glob('AuditMarkedGaugeAmbient-*.json'))[-1].read_text())
log = Path(gate['log_path']).read_text()
m = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3', log)
assert m
suppliers = re.findall(r'^USES (.+)$', log, re.M)
assert len(suppliers) == 20
assert "LITERAL_GAMMA_TOP_NO_OLD_GCHART_RECOGNITION" in log
supplied = re.findall(r'^SUPPLIED (.+)$', log, re.M)
assert len(supplied) == 1

providers = []
for scope, modules in [
    ('actual_same_g_marked_radial_gauge', ['SameGMarkedRadialGaugeTarget', 'SameGMarkedCoordinateGaugeTarget']),
    ('actual_compact_chart_top_extension', ['CompactChartTopTarget', 'CompactChartTopMain']),
    ('actual_marked_comparison_physical_room', ['MarkedBoundarySolidTorusCore', 'MarkedBoundarySolidTorusTarget']),
    ('actual_original_marked_boundary_isolation', ['MarkedBoundaryIsolationTarget']),
    ('actual_original_marked_boundary_placement', ['MarkedBoundaryPlacementTarget'])]:
    for module in modules:
        source = base / scope / 'source' / (module + '.lean')
        obj = effective(module)
        receipt, d = successful(source, obj)
        rel = 'research/git_codex/' + scope + '/source/' + source.name
        commit = subprocess.check_output(['git', 'log', '-1', '--format=%H', '--', rel],
                                        cwd=root.parents[2], text=True).strip()
        fixed = None
        if commit and subprocess.check_output(['git', 'show', commit + ':' + rel], cwd=root) == source.read_bytes():
            fixed = commit
        providers.append(dict(module=module, source=str(source), source_sha256=hashof(source),
            effective_object=str(obj), object_sha256=hashof(obj), receipt=str(receipt),
            fixed_source_commit=fixed,
            git_state='FIXED_GIT_SOURCE' if fixed else 'AUTHOR_COMPILED_SOURCE_BOUND_HOST_COMMIT_PENDING'))

result = dict(status='AUTHOR_COMPILED_CONDITIONAL_LITERAL_GAMMA_TOP_AMBIENT_GAUGE_FACTORY',
    checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(), raw_freeze=raw,
    final_zero_warning_module_count=4, final_modules=final,
    owned_count=int(m[1]), private_count=int(m[2]), generated_count=int(m[3]),
    actual_closure=int(m[4]), actual_suppliers=suppliers, exact_raw_producers=supplied,
    provider_bindings=providers, same_Dov_and_sigma=True,
    sigma_equality_kernel_proved='ambientOfCoordinate_sigma',
    literal_chart='markedBoundaryShift(beta) followed by SAME c; actual map Gamma',
    support='literal Gamma chart image of SAME coordinate support',
    support_in_same_protected_marked_carrier_and_U=True,
    whole_cap_fixed_using_actual_Gamma_source_recognition=True,
    old_Gchart_cap_recognition_not_in_actual_closure=True,
    whole_opposing_g_C_excluded_by_actual_whole_product_clear=True,
    forward_inverse_whole_cap_g_fixation_all_real_times=True,
    joint_TOP_forward_inverse_continuity=True,
    exact_normalGaugeVector_tracking_on_closed_disk_all_times_0_to_1=True,
    terminal_includes_normal_zero_without_nonzero_hypothesis=True,
    actual_pure_TOP_extension_supplier_used=True,
    hardcoded_infinity_smooth_family_not_in_actual_closure=True,
    no_new_hfree_or_g_compactness_or_smoothness_success_input=True,
    conditional_factory_coordinate_input='MarkedCoordinateRadialGauge SAME Dov',
    coordinate_producer_supplied_here=False,
    final_unconditional_gauge_producer='ROOT RESPONSIBILITY; must supply actual coordinate producer',
    finite_guards_unchanged=True, explicit_aliases_preserved=True, existing_provider_shadowed=False,
    failed_attempts_preserved=True, whole_library_recompiled=False,
    zero_framing_claimed=False, relative_round_standard_block_claimed=False,
    Whitney_DET_infinite_Casson_cancellation_proved=False, original_Poincare_complete=False,
    independent_semantic_review='PENDING')
(root / 'VERIFICATION.json').write_text(json.dumps(result, indent=2) + '\n')
print('PASS4ZERO; ALL' + m[1] + '/private' + m[2] + '/generated' + m[3] + '/closure' + m[4] +
      '/std3; 20 actual suppliers / 1 frozen raw; conditional SAME-Gamma TOP factory, same sigma, whole-cap/g fixed')
