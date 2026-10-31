#!/usr/bin/env python3
"""Own source-bound gate plus exact existing real-collar provider provenance."""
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
assert config['LEAN_PATH'].split(':')[1:] == parent['LEAN_PATH'].split(':')
paths = [Path(p) for p in config['LEAN_PATH'].split(':')]
modules = ['RadialShellTarget', 'RadialDirectionCore', 'RadialShellContinuous',
           'RadialShellMain', 'AuditRadialShell']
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

providers = []
for module in ['RadialCollarFormula', 'RadialCollarHomeomorph']:
    effective = next(p / (module + '.olean') for p in paths if (p / (module + '.olean')).exists())
    legacy_scope = effective.parent.parent
    source = legacy_scope / (module + '.lean')
    receipt = sorted((legacy_scope / 'build').glob(module + '-*.json'))[-1]
    d = json.loads(receipt.read_text())
    assert d['exit_code'] == 0 and h(source) == d['source_sha256']
    providers.append(dict(module=module, source=str(source), source_sha256=h(source),
        effective_object=str(effective), object_sha256=h(effective), original_receipt=str(receipt),
        original_receipt_sha256=h(receipt), existing_provider_replaced=False,
        original_receipt_has_source_snapshot_and_object_hash=False,
        limitation='Legacy receipt binds source hash and success; current effective object pinned separately. No fresh rebuild or retroactive modern source/object binding claimed.'))
(root / 'environment/existing_real_collar_providers.json').write_text(json.dumps(providers,indent=2)+'\n')

raw = '36cb8f0acffc7ef96fa422e2c882d7ee0a66e506'
raw_path = 'research/git_codex/' + root.name + '/source/RadialShellTarget.lean'
assert subprocess.check_output(['git', 'show', raw + ':' + raw_path], cwd=root) == (root / 'source/RadialShellTarget.lean').read_bytes()
audit = json.loads(sorted((root / 'build').glob('AuditRadialShell-*.json'))[-1].read_text())
log = Path(audit['log_path']).read_text()
g = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3', log)
assert g
uses = re.findall(r'^USES (.+)$', log, re.M)
assert len(uses) == 15 and len(set(uses)) == 15
assert 'SUPPLIED Poincare4D.ActualParametricRadialShell.parametricRadialShellTarget_holds Poincare4D.ActualParametricRadialShell.parametricRadialShellTarget' in log
v = dict(status='AUTHOR_COMPILED_PARAMETRIC_DIRECTION_PRESERVING_RADIAL_SHELL',
    task_id='CX-PARAMETRIC-RADIAL-SHELL-20261101',
    final_zero_warning_module_count=5, final_modules=rows,
    owned=int(g[1]), private=int(g[2]), generated=int(g[3]), actual_closure=int(g[4]),
    actual_suppliers=uses, exact_raw_supplier_count=1, raw_freeze=raw,
    existing_real_collar_providers=providers,
    inherited_providers_and_aliases_unchanged=True, only_new_own_prefix_added=True,
    arbitrary_topological_parameter_B_including_empty=True,
    literal_direction_preserving_complex_plane_homeomorphisms=True,
    actual_radius_swap_inverse_constructed=True,
    forward_inverse_joint_continuity_including_origin_and_both_seams=True,
    inner_formula='r*k(b,u) times SAME u for 0<=r<=r0',
    shell_formula='[r0*k+(r-r0)/(R-r0)*(R-r0*k)] times SAME u for r0<=r<=R',
    forward_and_inverse_identity_for_norm_ge_R=True,
    full_closedBall_R_invariant_both_directions=True, k_equal_one_plane_identity=True,
    successful_homeomorphism_input=False, smoothness_at_origin_claimed=False,
    angular_rotation_or_nullhomotopy_assumed=False,
    prior_rotating_radialRound_reimplemented=False,
    actual_A_uniform_bounds_discharged_in_this_generic_scope=False,
    prescribed_framing_zero_claimed=False, original_poincare_complete=False,
    independent_semantic_review='PENDING', whole_library_recompiled=False,
    finite_guards_unchanged=True, all_failed_attempts_preserved=True)
(root / 'VERIFICATION.json').write_text(json.dumps(v, indent=2)+'\n')
print('5 finalZERO; ALL'+str(v['owned'])+'/private'+str(v['private'])+'/generated'+str(v['generated'])+
      '/std3; closure'+str(v['actual_closure'])+';15suppliers/1exactraw; original theorem UNPROVED')
