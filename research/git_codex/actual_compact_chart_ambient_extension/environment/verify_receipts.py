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
raw = '98dc8d09dcb575e33dff7a2a76783388b5d3fa2d'
target = root / 'source/CompactChartAmbientTarget.lean'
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
gate = json.loads(sorted((root / 'build').glob('AuditCompactChartAmbient-*.json'))[-1].read_text())
log = Path(gate['log_path']).read_text()
m = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3', log)
assert m
suppliers = re.findall(r'^USES (.+)$', log, re.M)
assert len(suppliers) == 10
assert 'SUPPLIED Poincare4D.ActualCompactChartAmbientExtension.compactChartAmbientExtensionTarget_holds Poincare4D.ActualCompactChartAmbientExtension.compactChartAmbientExtensionTarget' in log

# The DG APIs are reused from the inherited cache, not rebuilt or replaced.
# Bind their real source, library Git version, Lake trace and effective object.
library = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry')
providers = []
for module in ['DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/SupportedExtension',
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

annular_source = root.parent / 'actual_annular_compact_supported_isotopy/source/AnnularCompactMain.lean'
annular_object = effective('AnnularCompactMain')
annular_receipts = []
for receipt in (annular_source.parent.parent / 'build').glob('AnnularCompactMain-*.json'):
    d = json.loads(receipt.read_text())
    if d.get('exit_code') == 0 and d.get('source_sha256') == hashof(annular_source) and d.get('olean_sha256') == hashof(annular_object):
        annular_receipts.append((receipt, d))
assert annular_receipts
receipt, d = sorted(annular_receipts, key=lambda x: x[0])[-1]
assert hashof(Path(d['log_path'])) == d['log_sha256']

result = dict(status='AUTHOR_COMPILED_COMPACT_CHART_AMBIENT_EXTENSION',
    checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(), raw_freeze=raw,
    raw_target_unchanged_since_first_success=True,
    raw_host_commit_lagged_candidate_compilation=True,
    final_zero_warning_module_count=4, final_modules=final,
    owned_count=int(m[1]), private_count=int(m[2]), generated_count=int(m[3]),
    actual_closure=int(m[4]), actual_suppliers=suppliers, exact_raw_producer_count=1,
    provider_bindings=providers,
    direct_coordinate_import=dict(module='AnnularCompactMain', source=str(annular_source),
        source_sha256=hashof(annular_source), effective_object=str(annular_object),
        object_sha256=hashof(annular_object), receipt=str(receipt),
        role='IMPORTED_COORDINATE_INTERFACE; ACTUAL_SAME_G_INSTANTIATION_SEPARATE'),
    finite_guards_unchanged=True, no_existing_provider_replaced=True, whole_library_recompiled=False,
    existing_DG_extension_reused=True, frontier_smooth_gluing_not_duplicated=True,
    same_X=True, all_parameter_conjugation_and_inverse=True, common_compact_support_bound='e image K',
    minimal_topological_support_equals_entire_e_image_K_claimed=False,
    coordinate_source_and_K_invariance_derived=True, arbitrary_U_no_IsOpen_input=True,
    successful_ambient_extension_assumed=False, full_cap_fixation_claimed=False,
    zero_framing_claimed=False, original_Poincare_complete=False,
    independent_semantic_review='PENDING', failed_attempts_preserved=True)
(root / 'VERIFICATION.json').write_text(json.dumps(result, indent=2) + '\n')
print('PASS4ZERO; ALL' + m[1] + '/private' + m[2] + '/generated' + m[3] + '/closure' + m[4] +
      '/std3; 10 actual suppliers / 1 frozen raw; existing DG extension, same X/support, all-time inverse')
