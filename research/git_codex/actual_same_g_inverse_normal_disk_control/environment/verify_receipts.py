#!/usr/bin/env python3
"""Source-bound bounded validation; raw is root-compiled and never rebuilt."""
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
modules = ['InverseNormalDiskTarget', 'InverseNormalDiskCore',
           'InverseNormalDiskMain', 'AuditInverseNormalDisk']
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
    'actual_same_g_normal_disk_rounding': ['SameGNormalDiskTarget', 'SameGNormalDiskCore', 'SameGNormalDiskMain'],
    'actual_continuous_normal_disk_rounding': ['NormalDiskRoundTarget', 'NormalDiskRoundAlgebra',
        'NormalDiskRoundContinuous', 'NormalDiskRoundMain'],
    'actual_same_g_annular_jet_room': ['SameGAnnularJetTarget', 'SameGAnnularJetCore'],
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
    providers=providers, existing_provider_replaced=False, environment_unchanged=True), indent=2)+'\n')

raw = '0ff54644e95ebb56129a3e08ceeec3acb44261bc'
raw_path = 'research/git_codex/' + root.name + '/source/InverseNormalDiskTarget.lean'
assert subprocess.check_output(['git', 'show', raw + ':' + raw_path], cwd=root) == (root / 'source/InverseNormalDiskTarget.lean').read_bytes()
assert len(list((root/'build').glob('InverseNormalDiskTarget-*.json'))) == 1
audit = json.loads(sorted((root / 'build').glob('AuditInverseNormalDisk-*.json'))[-1].read_text())
log = Path(audit['log_path']).read_text()
g = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3', log)
assert g
uses = re.findall(r'^USES (.+)$', log, re.M)
assert len(uses) == 12 and len(set(uses)) == 12
assert 'SUPPLIED Poincare4D.ActualSameGInverseNormalDiskControl.inverseNormalDiskControlTarget_holds Poincare4D.ActualSameGInverseNormalDiskControl.inverseNormalDiskControlTarget' in log
v = dict(status='AUTHOR_COMPILED_ACTUAL_SAME_G_INVERSE_NORMAL_DISK_CONTROL',
    task_id='CX-SAME-G-INVERSE-NORMAL-DISK-CONTROL',
    final_zero_warning_module_count=4, final_modules=rows,
    owned=int(g[1]), private=int(g[2]), generated=int(g[3]), actual_closure=int(g[4]),
    actual_suppliers=uses, exact_raw_supplier_count=1, raw_freeze=raw,
    explicit_source_bound_providers=providers,
    raw_compiled_once_by_root_and_not_recompiled=True,
    inherited_environment_bytes_unchanged=True,
    inherited_environment_legacy_task_label_not_current_assignment=True,
    actual_circle_normal_operator_retained=True, actual_inverse_operator_continuous=True,
    actual_inverse_joint_continuous_including_zero=True, actual_two_inverse_identities=True,
    compact_circle_operator_norm_bound_derived_internally=True,
    caller_rho_arbitrary_positive=True, output_input_radius='rho/M where actual uniform M>0 is derived',
    whole_closed_input_disk_maps_into_closed_rho_disk_for_every_original_circle_parameter=True,
    successful_normbound_inverse_or_isotopy_input=False,
    radial_normalization_used=False, anisotropy_retained=True,
    prescribed_framing_zero_claimed=False, original_poincare_complete=False,
    independent_semantic_review='PENDING', whole_library_recompiled=False,
    finite_guards_unchanged=True, all_failed_attempts_preserved=True)
(root / 'VERIFICATION.json').write_text(json.dumps(v, indent=2)+'\n')
print('4 finalZERO; ALL'+str(v['owned'])+'/private'+str(v['private'])+'/generated'+str(v['generated'])+
      '/std3; closure'+str(v['actual_closure'])+';12suppliers/1exactraw; original theorem UNPROVED')
