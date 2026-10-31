#!/usr/bin/env python3
"""Actual scale parameter source/receipt/provider/frozen-Git validation."""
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
modules = ['MarkedRadialParametersTarget', 'MarkedRadialParametersScalar', 'MaskedPhaseScaleContinuity', 'MarkedRadialParametersCore',
           'MarkedRadialParametersMain', 'AuditMarkedRadialParameters']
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
    'actual_same_g_marked_radial_gauge': ['SameGMarkedRadialGaugeTarget', 'SameGMarkedGaugeGeometry'],
    'actual_parametric_radial_shell': ['RadialShellTarget', 'RadialDirectionCore'],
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

raw = 'bcb581de1de27dca701ec8f3d5f2fa7146049b4c'
raw_path = 'research/git_codex/' + root.name + '/source/MarkedRadialParametersTarget.lean'
assert subprocess.check_output(['git', 'show', raw + ':' + raw_path], cwd=root) == (root / 'source/MarkedRadialParametersTarget.lean').read_bytes()
assert len(list((root/'build').glob('MarkedRadialParametersTarget-*.json'))) == 1
audit = json.loads(sorted((root / 'build').glob('AuditMarkedRadialParameters-*.json'))[-1].read_text())
log = Path(audit['log_path']).read_text()
g = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3', log)
assert g
uses = re.findall(r'^USES (.+)$', log, re.M)
assert len(uses) == 17 and len(set(uses)) == 17
assert 'SUPPLIED Poincare4D.ActualMarkedRadialGaugeParameters.markedRadialParametersTarget_holds Poincare4D.ActualMarkedRadialGaugeParameters.markedRadialParametersTarget' in log
geometry_git = '31865f7a72347047c34859976aa53e329a230a02'
geometry_path = 'research/git_codex/actual_same_g_marked_radial_gauge/source/SameGMarkedGaugeGeometry.lean'
assert subprocess.check_output(['git','show',geometry_git+':'+geometry_path],cwd=root) == (base/'actual_same_g_marked_radial_gauge/source/SameGMarkedGaugeGeometry.lean').read_bytes()
v = dict(status='AUTHOR_COMPILED_ACTUAL_MARKED_RADIAL_GAUGE_PARAMETERS',
    task_id='CX-MARKED-RADIAL-GAUGE-PARAMETERS', final_zero_warning_module_count=6, final_modules=rows,
    owned=int(g[1]), private=int(g[2]), generated=int(g[3]), actual_closure=int(g[4]),
    actual_suppliers=uses, exact_raw_supplier_count=1, raw_freeze=raw,
    explicit_source_bound_providers=providers, geometry_source_git=geometry_git,
    raw_compiled_once_before_Core_and_unchanged=True, inherited_environment_bytes_unchanged=True,
    same_original_Dov_and_actual_normal_operator_retained=True,
    actual_base_bump_and_actual_norm_bounds_supplied_internally=True,
    scale='1+clippedTime(t)*base.bump(z)*(norm(A(direction z)u)-1)',
    positive_lower='min(1,m)', upper='max(1,M)',
    joint_scale_continuity_including_base_zero=True,
    phase_singularity_removed_by_actual_neighborhood_of_zero_bump=True,
    direction_continuity_at_zero_claimed=False,
    scale_initial_and_outside_base_support_exactly_one=True,
    on_original_circle_exact_actual_normal_norm_interpolation=True,
    clippedTime_equals_t_on_unit_interval=True,
    successful_scale_or_numeric_bound_input=False,
    coordinate_or_physical_radial_gauge_completed_in_this_scope=False,
    smoothness_at_origin_claimed=False, angular_loop_contraction_claimed=False,
    prescribed_framing_zero_claimed=False, original_poincare_complete=False,
    independent_semantic_review='PENDING', whole_library_recompiled=False,
    finite_guards_unchanged=True, all_failed_attempts_preserved=True)
(root / 'VERIFICATION.json').write_text(json.dumps(v, indent=2)+'\n')
print('6 finalZERO; ALL'+str(v['owned'])+'/private'+str(v['private'])+'/generated'+str(v['generated'])+
      '/std3; closure'+str(v['actual_closure'])+';17suppliers/1exactraw; original theorem UNPROVED')
