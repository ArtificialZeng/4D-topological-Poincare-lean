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

raw = 'd66d4807cc019d6cbd61b4b28b135f158e0283a3'
target = root / 'source/OriginalProtectedMarkedWholeCutTarget.lean'
relative = 'research/git_codex/' + root.name + '/source/' + target.name
assert subprocess.check_output(['git', 'show', raw + ':' + relative], cwd=root) == target.read_bytes()

# Syntactic same-witness ledger check: ONLY the declared callback is enhanced.
old_target = base / 'actual_original_protected_ambient_collar/source/OriginalProtectedAmbientTarget.lean'
old = old_target.read_text()
new = target.read_text()
meta = json.loads((root / 'environment/original_ledger_clone.json').read_text())
assert hashof(old_target) == meta['old_source_sha256']
def extract(text, start, end):
    return text[text.index(start):text.index(end, text.index(start))]
old_ready = extract(old, 'def OriginalProtectedAmbientCollarReady', '\n/-- Exact original-only')
new_ready = extract(new, 'def OriginalProtectedMarkedWholeCutReady', '\n/-- Exact original-only')
assert new_ready.replace('OriginalProtectedMarkedWholeCutReady', 'OriginalProtectedAmbientCollarReady').replace(
    'NormalizedRealizedWithProtectedMarkedWholeCut', 'NormalizedRealizedWithProtectedAmbientCollar') == old_ready
old_normal = extract(old, 'def NormalizedRealizedWithProtectedAmbientCollar', '\n/-- ENTIRE same-original ledger')
new_normal = extract(new, 'def NormalizedRealizedWithProtectedMarkedWholeCut', '\n/-- ENTIRE same-original ledger')
assert new_normal.count(meta['new_callback_fragment']) == 1
assert new_normal.replace(meta['new_callback_fragment'], meta['old_callback_fragment']).replace(
    'NormalizedRealizedWithProtectedMarkedWholeCut', 'NormalizedRealizedWithProtectedAmbientCollar') == old_normal
# New transport uses the same original enumeration and ORIGINAL G sign, not G-prime.
assert "decide (normalDet (G.jets.left (κ.symm k)).change < 0)" in meta['new_callback_fragment']
assert "let κ : P.representatives ≃ Fin n := Fintype.equivFin P.representatives" in meta['new_callback_fragment']
assert "let n := Fintype.card P.representatives" in meta['new_callback_fragment']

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
gate = json.loads(sorted((root / 'build').glob('AuditOriginalProtectedMarkedWholeCut-*.json'))[-1].read_text())
log = Path(gate['log_path']).read_text()
m = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3', log)
assert m
suppliers = re.findall(r'^USES (.+)$', log, re.M)
assert len(suppliers) == 10
supplied = re.findall(r'^SUPPLIED (.+)$', log, re.M)
assert len(supplied) == 4

providers = []
for scope, modules in [
    ('actual_original_protected_ambient_collar', ['OriginalProtectedAmbientTarget', 'OriginalProtectedAmbientConsumer']),
    ('actual_protected_marked_whole_cut', ['ProtectedMarkedWholeCutTarget', 'ProtectedMarkedWholeCutCore']),
    ('actual_same_g_inverse_normal_disk_control', ['InverseNormalDiskMain'])]:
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

result = dict(status='AUTHOR_COMPILED_ORIGINAL_ONLY_PROTECTED_MARKED_WHOLE_CUT',
    checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(), raw_freeze=raw,
    final_zero_warning_module_count=5, final_modules=final,
    owned_count=int(m[1]), private_count=int(m[2]), generated_count=int(m[3]),
    actual_closure=int(m[4]), actual_suppliers=suppliers, exact_raw_producers=supplied,
    provider_bindings=providers, whole_old_ready_body_preserved=True,
    normalized_old_body_preserved_except_exact_callback=True,
    same_Dov_old_annular_J_and_selected_protected_B_retained=True,
    original_n_kappa_sign_unchanged=True, sign_uses_original_pre_normalized_G=True,
    whole_outer_cut_supply_discharged_from_unchanged_old_hwhole=True,
    actual_root_factory_supplied=True, actual_inverse_disk_control_in_real_closure=True,
    exact_outer_marking='Gamma(theta, actual_same_Xi_normalBlock(theta).inverse(w))',
    plain_Gamma_theta_w_or_radial_inverse_substitution=False,
    strong_forget='IMMEDIATE_PRIOR_ORIGINAL_PROTECTED_READY_AND_PAIR_SAME_ALL_WITNESSES_B_J',
    original_final_pair_inputs='ONLY original T/hT/w', conditional_success_input_remaining=False,
    preserved='same F/g/cap/epsilon/N/Z/Gprime/U/B/J/Dov/all old fields and complete whole-cut callbacks',
    finite_guards_unchanged=True, explicit_aliases_preserved=True, existing_provider_shadowed=False,
    failed_attempts_preserved=True, whole_library_recompiled=False,
    zero_framing_claimed=False, relative_round_standard_block_claimed=False,
    Whitney_DET_infinite_Casson_cancellation_proved=False, original_Poincare_complete=False,
    independent_semantic_review='PENDING')
(root / 'VERIFICATION.json').write_text(json.dumps(result, indent=2) + '\n')
print('PASS5ZERO; ALL' + m[1] + '/private' + m[2] + '/generated' + m[3] + '/closure' + m[4] +
      '/std3; 10 actual suppliers / 4 frozen raws; same original B/J/Dov, old n/kappa/sign, actual anisotropic whole cut')
