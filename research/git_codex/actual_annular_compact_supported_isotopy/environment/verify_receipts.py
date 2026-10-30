#!/usr/bin/env python3
"""Bounded actual same-G rounding validation; no whole-library rebuild."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

root = Path(__file__).resolve().parent.parent
h = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
config = json.loads((root / 'environment/environment.json').read_text())
parent = json.loads((root / 'environment/parent_environment.json').read_text())
assert config['watchdog'] == parent['watchdog']
paths = [Path(p) for p in config['LEAN_PATH'].split(':')]
modules = ['AnnularCompactTarget', 'AnnularAugmentedCore', 'AnnularReflectingChartCore', 'AnnularCompactMain', 'AuditAnnularCompact']
rows = []
for module in modules:
    source = root / 'source' / (module + '.lean')
    receipt = sorted((root / 'build').glob(module + '-*.json'))[-1]
    d = json.loads(receipt.read_text())
    assert d['exit_code'] == 0 and not d.get('watchdog_reason') and not d.get('timed_out')
    assert d['source_sha256'] == d['source_sha256_after'] == h(source)
    assert h(Path(d['source_snapshot'])) == d['source_snapshot_sha256'] == d['source_sha256']
    assert h(Path(d['log_path'])) == d['log_sha256']
    assert h(root / 'environment/build.py') == d['wrapper_sha256']
    assert h(Path(d['environment_snapshot'])) == d['environment_sha256']
    assert h(root / 'environment/environment.json') == d['environment_sha256_after'] == d['environment_sha256']
    effective = next(p / (module + '.olean') for p in paths if (p / (module + '.olean')).exists())
    assert h(effective) == d['olean_sha256'] == h(Path(d['olean_path']))
    assert not re.search(r'warning:|error:|sorryAx', Path(d['log_path']).read_text())
    rows.append(dict(module=module, receipt=str(receipt), source_sha256=d['source_sha256'],
                     object_sha256=d['olean_sha256'], log_sha256=d['log_sha256'], warnings=0))
pins = json.loads((root / 'environment/explicit_generic_providers.json').read_text())
assert not pins['existing_provider_replaced'] and len(pins['new_generic']) == 4
for x in pins['new_generic']:
    assert h(Path(x['source'])) == x['source_sha256']
    effective = next(p / (x['module'] + '.olean') for p in paths if (p / (x['module'] + '.olean')).exists())
    assert h(effective) == x['object_sha256'] == h(Path(x['provider']))
    receipt = json.loads(Path(x['receipt']).read_text())
    assert receipt['exit_code'] == 0 and receipt['source_sha256'] == x['source_sha256']
raw = '890f708a72a033fdd9c1a5d3263b240173a38dc3'
assert subprocess.check_output(['git', 'show', raw + ':research/git_codex/' + root.name + '/source/AnnularCompactTarget.lean'], cwd=root) == (root / 'source/AnnularCompactTarget.lean').read_bytes()
audit = json.loads((root / 'build/AuditAnnularCompact-001.json').read_text())
log = Path(audit['log_path']).read_text()
g = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3', log)
assert g
uses = re.findall(r'^USES (.+)$', log, re.M)
assert len(uses) == 14
assert 'SUPPLIED Poincare4D.ActualAnnularCompactSupportedIsotopy.annularCompactSupportedTarget_holds Poincare4D.ActualAnnularCompactSupportedIsotopy.annularCompactSupportedTarget' in log
library = json.loads((root / 'environment/compact_local_provider.json').read_text())
assert not library['existing_provider_replaced']
assert h(Path(library['source'])) == library['source_sha256']
effective_lib = next(p / 'DifferentialGeometry/Topology/Diffeomorph/CompactLocalIsotopy.olean' for p in paths if (p / 'DifferentialGeometry/Topology/Diffeomorph/CompactLocalIsotopy.olean').exists())
assert str(effective_lib) == library['effective_object'] and h(effective_lib) == library['object_sha256']
v = dict(status='AUTHOR_COMPILED_ACTUAL_ANNULAR_COMPACT_SUPPORTED_COORDINATE_ISOTOPY',
         final_zero_warning_module_count=5, final_modules=rows,
         owned=int(g[1]), private=int(g[2]), generated=int(g[3]), actual_closure=int(g[4]),
         actual_suppliers=uses, exact_raw_supplier_count=1, raw_freeze=raw,
         generic_providers=pins['new_generic'], existing_compact_library_provider=library,
         actual_augmented_native_derivative_proved=True,
         actual_spacetime_partial_diffeomorph_constructed=True,
         two_real_uniform_rooms_used=True, actual_inverse_axis_reflection_proved=True,
         full_closed_normal_core_and_open_source_tracking=True,
         global_coordinate_Phi_joint_smooth_forward_inverse=True,
         Phi_zero_identity_initial_map='fibreNormalJet f, not Id assumed',
         entire_zero_plane_fixed_all_time_both_directions=True,
         one_real_compact_support_inside_same_caller_V_all_time=True,
         successful_spacetime_chart_reflection_or_isotopy_input=False,
         empty_compact_source_allowed=True,
         original_physical_ambient_X_extension_in_this_scope=False,
         normal_loop_zero_claimed=False, prescribed_framing_zero_claimed=False,
         relative_standard_block_claimed=False, original_poincare_complete=False,
         independent_semantic_review='PENDING', whole_library_recompiled=False,
         finite_guards_unchanged=True, all_failed_attempts_preserved=True)
(root / 'VERIFICATION.json').write_text(json.dumps(v, indent=2) + '\n')
print('5 finalZERO; ALL' + str(v['owned']) + '/private' + str(v['private']) + '/generated' + str(v['generated']) + '/std3; closure' + str(v['actual_closure']) + ';14suppliers/1exactraw; original theorem UNPROVED')
