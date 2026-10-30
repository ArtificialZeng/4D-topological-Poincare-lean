#!/usr/bin/env python3
"""Bounded source-bound author validation of the actual SAME-X collar packet."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

root = Path(__file__).resolve().parent.parent
base = root.parent
h = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
config = json.loads((root / 'environment/environment.json').read_text())
parent = json.loads((root / 'environment/parent_environment.json').read_text())
assert config['watchdog'] == parent['watchdog']
paths = [Path(p) for p in config['LEAN_PATH'].split(':')]
modules = ['SameGAmbientTarget', 'SameGAmbientNative', 'SameGAmbientCore',
           'SameGAmbientMain', 'AuditSameGAmbient']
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

provider_scopes = {
    'actual_same_g_annular_jet_room': ['SameGAnnularJetTarget', 'SameGAnnularJetCore'],
    'actual_annular_compact_supported_isotopy': ['AnnularCompactTarget', 'AnnularAugmentedCore',
        'AnnularReflectingChartCore', 'AnnularCompactMain'],
    'actual_compact_chart_ambient_extension': ['CompactChartAmbientTarget',
        'CompactChartAmbientCore', 'CompactChartAmbientMain'],
}
providers = []
for scope, names in provider_scopes.items():
    for module in names:
        p = base / scope
        source = p / 'source' / (module + '.lean')
        receipt = sorted((p / 'build').glob(module + '-*.json'))[-1]
        d = json.loads(receipt.read_text())
        assert d['exit_code'] == 0 and not d.get('watchdog_reason')
        assert h(source) == d['source_sha256'] == d['source_sha256_after']
        effective = next(q / (module + '.olean') for q in paths if (q / (module + '.olean')).exists())
        assert h(effective) == d['olean_sha256']
        providers.append(dict(module=module, source=str(source), source_sha256=h(source),
            receipt=str(receipt), provider=str(effective), object_sha256=h(effective)))
(root / 'environment/explicit_providers.json').write_text(json.dumps(dict(
    providers=providers, existing_provider_replaced=False, scope_prefix_only=True), indent=2)+'\n')

raw = '3a874281522bbb811760b9967df786a1c6b81cfd'
raw_path = 'research/git_codex/' + root.name + '/source/SameGAmbientTarget.lean'
assert subprocess.check_output(['git', 'show', raw + ':' + raw_path], cwd=root) == (root / 'source/SameGAmbientTarget.lean').read_bytes()
audit = json.loads(sorted((root / 'build').glob('AuditSameGAmbient-*.json'))[-1].read_text())
log = Path(audit['log_path']).read_text()
g = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3', log)
assert g
uses = re.findall(r'^USES (.+)$', log, re.M)
assert len(uses) == 17 and len(set(uses)) == 17
assert 'SUPPLIED Poincare4D.ActualSameGSupportedAmbientCollar.sameGSupportedAmbientCollarTarget_holds Poincare4D.ActualSameGSupportedAmbientCollar.sameGSupportedAmbientCollarTarget' in log

library_module = 'DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/SupportedExtension.olean'
effective_library = next(p / library_module for p in paths if (p / library_module).exists())
project = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
library_source = project / 'stable435/differential-geometry/DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/SupportedExtension.lean'
library = dict(module=library_module, effective_object=str(effective_library), object_sha256=h(effective_library),
    source=str(library_source), observed_source_sha256=h(library_source), existing_provider_replaced=False,
    fresh_library_source_bound_receipt_claimed=False,
    verification='Exact loaded object bytes plus actual theorem application and proof closure; no library rebuild')
(root / 'environment/supported_extension_provider.json').write_text(json.dumps(library,indent=2)+'\n')
v = dict(status='AUTHOR_COMPILED_ACTUAL_SAME_X_SUPPORTED_AMBIENT_COLLAR',
    final_zero_warning_module_count=5, final_modules=rows,
    owned=int(g[1]), private=int(g[2]), generated=int(g[3]), actual_closure=int(g[4]),
    actual_suppliers=uses, exact_raw_supplier_count=1, raw_freeze=raw,
    explicit_source_bound_providers=providers, existing_supported_extension_library=library,
    original_manifold_X_and_G_Xi_U_retained=True, successful_isotopy_or_extension_input=False,
    supported_coordinate_sigma_retained_without_shrink=True,
    initial_carrier_derived_from_actual_terminal_and_inverse_invariance=True,
    ambient_H_joint_manifold_smooth_forward_inverse=True, ambient_H0_identity=True,
    compact_support_subset_same_U_all_real_times_forward_inverse=True,
    full_original_unit_capcircle_fixed_all_real_times_forward_inverse=True,
    full_closed_normal_core_literal_physical_tracking=True,
    terminal_original_markedBoundaryPhysical=True,
    initial_family='G.H(theta,normalBlock SAME Xi theta w); actual possibly nonzero A loop retained',
    whole_cap_or_other_g_fixed_claimed=False, prescribed_framing_zero_claimed=False,
    relative_standard_block_claimed=False, DET_claimed=False, infinite_Casson_claimed=False,
    original_poincare_complete=False, independent_semantic_review='PENDING',
    whole_library_recompiled=False, finite_guards_unchanged=True, all_failed_attempts_preserved=True)
(root / 'VERIFICATION.json').write_text(json.dumps(v, indent=2)+'\n')
print('5 finalZERO; ALL'+str(v['owned'])+'/private'+str(v['private'])+'/generated'+str(v['generated'])+
      '/std3; closure'+str(v['actual_closure'])+';17suppliers/1exactraw; original theorem UNPROVED')
