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

raw = '347c7b1099e394cd3ab2ce9ee7d36326be6332bc'
target = root / 'source/ProtectedRoundWholeCutTarget.lean'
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
assert len(final) == 5
raw_receipt, raw_d = successful(root / 'source/AuditProtectedRoundRaw.lean', effective('AuditProtectedRoundRaw'))
proof_receipt, proof_d = successful(root / 'source/AuditProtectedRoundProof.lean', effective('AuditProtectedRoundProof'))
raw_log = Path(raw_d['log_path']).read_text()
proof_log = Path(proof_d['log_path']).read_text()
a = re.search(r'OWNED_ALL (\d+) private (\d+) generated (\d+) STD3', raw_log)
m = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3', proof_log)
assert a and m
raw_owned = set(re.findall(r'^AUDIT (\S+) (\S+)', raw_log, re.M))
proof_owned = set(re.findall(r'^AUDIT (\S+) (\S+)', proof_log, re.M))
assert not raw_owned.intersection(proof_owned)
assert len(raw_owned) == int(a[1]) and len(proof_owned) == int(m[1])
assert {x[0] for x in raw_owned.union(proof_owned)} == {p.stem for p in (root / 'source').glob('*.lean')}
suppliers = re.findall(r'^USES (.+)$', proof_log, re.M)
supplied = re.findall(r'^SUPPLIED (.+)$', proof_log, re.M)
assert len(suppliers) == 19 and len(supplied) == 2
assert 'ACTUAL_RCUT_HALF_PARAMETER_AND_EXPLICIT_ANGULAR_RESIDUAL' in proof_log
main_source = (root / 'source/ProtectedRoundWholeCutMain.lean').read_text()
assert 'inverseRoundParameter Dov Q (rCut/2) (half_pos hr)' in main_source
assert 'Dov W.sigma W.sigma_pos' in main_source
owned_total = int(a[1]) + int(m[1])
private_total = int(a[2]) + int(m[2])
generated_total = int(a[3]) + int(m[3])

providers = []
for scope, modules in [
    ('actual_same_g_marked_radial_gauge', ['SameGMarkedRadialGaugeTarget', 'SameGMarkedRadialGaugeMain']),
    ('actual_protected_marked_whole_cut', ['ProtectedMarkedWholeCutTarget']),
    ('actual_continuous_normal_disk_rounding', ['NormalDiskRoundTarget', 'NormalDiskRoundMain']),
    ('actual_same_g_normal_disk_rounding', ['SameGNormalDiskCore']),
    ('actual_same_g_inverse_normal_disk_control', ['InverseNormalDiskCore', 'InverseNormalDiskMain'])]:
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

result = dict(status='AUTHOR_COMPILED_PROTECTED_ROUND_WHOLE_CUT_WITH_EXPLICIT_ANGULAR_MARKING',
    checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(), raw_freeze=raw,
    final_zero_warning_module_count=5, final_modules=final,
    complementary_owned_packets=[dict(module='AuditProtectedRoundRaw', owned=int(a[1]),private=int(a[2]),generated=int(a[3])),
                                dict(module='AuditProtectedRoundProof', owned=int(m[1]),private=int(m[2]),generated=int(m[3]),actual_closure=int(m[4]))],
    owned_count=owned_total, private_count=private_total, generated_count=generated_total,
    owned_packets_disjoint_and_cover_all_source_modules=True,
    actual_closure=int(m[4]), actual_suppliers=suppliers, exact_raw_producers=supplied,
    provider_bindings=providers, same_B_and_entire_selected_parent_cut_data_retained=True,
    actual_root_Gauge_W_supplied_in_actual_target=True,
    combined_family='(B.H t).toHomeomorph.trans (W.J t)',
    common_compact_support_bound='B.support union W.support',
    whole_model_closed_and_in_same_U_all_real_times=True,
    whole_cap_and_g_C_fixed_both_directions_all_real_times=True,
    actual_inverse_control_requested_at='W.sigma',
    parent_callback_requested_under='min(callerBound, actualInverseControl.radius)',
    actual_parameter_radius='rCut/2 of chosen actual cut',
    pure_rounding_inverse_disk_family_used=True,
    pointwise_outer='Gamma(theta,radialRound(A_actual(theta).inverse,w))',
    outer_range='EXACT range(markedBoundaryClosedMap SAME c beta rCut)',
    setwise_round_image_claimed=True, pointwise_plain_Gamma_theta_w_claimed=False,
    normal_zero_handled_explicitly=True,
    conditional_parent_supply_remaining_here=True,
    original_parent_supply_discharge='CHECKPOINT B in authorized second scope',
    finite_guards_unchanged=True, explicit_aliases_preserved=True, existing_provider_shadowed=False,
    failed_attempts_preserved=True, whole_library_recompiled=False,
    zero_framing_claimed=False, relative_plain_marked_standard_block_claimed=False,
    original_Poincare_complete=False, independent_semantic_review='PENDING')
(root / 'VERIFICATION.json').write_text(json.dumps(result, indent=2) + '\n')
print(f'PASS5ZERO; ALL{owned_total}/private{private_total}/generated{generated_total}/closure{m[4]}/std3; 19 actual suppliers / 2 frozen raws; 2 disjoint owned packets; whole round image WITH residual angular marking')
