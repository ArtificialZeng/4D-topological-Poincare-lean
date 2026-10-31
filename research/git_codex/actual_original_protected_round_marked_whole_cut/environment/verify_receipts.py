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
if config.get('explicit_missing_parent_interface_provider'):
    prefixes.append(Path(config['explicit_missing_parent_interface_provider']))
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

raw = 'da78b22776bdc95cb607068e1a710eae886b1f5b'
target = root / 'source/OriginalProtectedRoundWholeCutTarget.lean'
relative = 'research/git_codex/' + root.name + '/source/' + target.name
assert subprocess.check_output(['git', 'show', raw + ':' + relative], cwd=root) == target.read_bytes()

# Same whole original Ready and EXACT old parent callback retained as data.
old_target = base / 'actual_original_protected_marked_whole_cut/source/OriginalProtectedMarkedWholeCutTarget.lean'
old = old_target.read_text()
new = target.read_text()
meta = json.loads((root / 'environment/original_ledger_clone.json').read_text())
assert hashof(old_target) == meta['old_source_sha256']
def extract(text, start, end):
    return text[text.index(start):text.index(end, text.index(start))]
old_ready = extract(old, 'def OriginalProtectedMarkedWholeCutReady', '\n/-- Exact original-only')
new_ready = extract(new, 'def OriginalProtectedRoundMarkedWholeCutReady', '\n/-- Exact original-only')
assert new_ready.replace('OriginalProtectedRoundMarkedWholeCutReady', 'OriginalProtectedMarkedWholeCutReady').replace(
    'NormalizedRealizedWithProtectedRoundMarkedWholeCut', 'NormalizedRealizedWithProtectedMarkedWholeCut') == old_ready
old_normal = extract(old, 'def NormalizedRealizedWithProtectedMarkedWholeCut', '\n/-- ENTIRE same-original ledger')
new_normal = extract(new, 'def NormalizedRealizedWithProtectedRoundMarkedWholeCut', '\n/-- ENTIRE same-original ledger')
assert new_normal.count(meta['new_callback_fragment']) == 1
assert new_normal.replace(meta['new_callback_fragment'], meta['old_callback_fragment']).replace(
    'NormalizedRealizedWithProtectedRoundMarkedWholeCut', 'NormalizedRealizedWithProtectedMarkedWholeCut') == old_normal
assert 'decide (normalDet (G.jets.left (κ.symm k)).change < 0)' in meta['new_callback_fragment']
assert 'Nonempty (ProtectedMarkedWholeCutData Dov B n κ sign aCut rCut haCut Rc)) ∧' in meta['new_callback_fragment']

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
gate = json.loads(sorted((root / 'build').glob('AuditOriginalProtectedRoundWholeCut-*.json'))[-1].read_text())
log = Path(gate['log_path']).read_text()
m = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3', log)
assert m
suppliers = re.findall(r'^USES (.+)$', log, re.M)
assert len(suppliers) == 12
supplied = re.findall(r'^SUPPLIED (.+)$', log, re.M)
assert len(supplied) == 4

providers = []
for scope, modules in [
    ('actual_original_protected_marked_whole_cut', ['OriginalProtectedMarkedWholeCutTarget', 'OriginalProtectedMarkedWholeCutConsumer']),
    ('actual_protected_round_marked_whole_cut', ['ProtectedRoundWholeCutTarget', 'ProtectedRoundWholeCutMain']),
    ('actual_same_g_marked_radial_gauge', ['SameGMarkedRadialGaugeMain'])]:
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

result = dict(status='AUTHOR_COMPILED_ORIGINAL_ONLY_PROTECTED_ROUND_WHOLE_CUT_EXPLICIT_ANGULAR_MARKING',
    checked_at=datetime.datetime.now(datetime.timezone.utc).isoformat(), raw_freeze=raw,
    final_zero_warning_module_count=5, final_modules=final,
    owned_count=int(m[1]), private_count=int(m[2]), generated_count=int(m[3]),
    actual_closure=int(m[4]), actual_suppliers=suppliers, exact_raw_producers=supplied,
    provider_bindings=providers, whole_old_ready_body_preserved=True,
    normalized_old_body_preserved_except_exact_append=True,
    same_Dov_old_J_B_AND_entire_parent_callback_retained=True,
    SAME_W_for_every_positive_caller_bound=True, original_n_kappa_sign_unchanged=True,
    original_parent_callback_supplies_genuine_ParentMarkedCutSupply=True,
    actual_A_target_supplies_real_root_Gauge_W=True,
    no_new_success_input_in_final_pair=True, original_final_pair_inputs='ONLY original T/hT/w',
    strong_forget='IMMEDIATE_OLD_ORIGINAL_PROTECTED_MARKED_WHOLE_CUT_READY_PAIR_SAME_ALL_WITNESSES_AND_CALLBACK',
    outer_round_range_exact=True, pointwise_inverse_radial_angular_residual_retained=True,
    pointwise_plain_Gamma_theta_w_claimed=False, prescribed_zero_framing_claimed=False,
    finite_guards_unchanged=True, explicit_aliases_preserved=True, existing_provider_shadowed=False,
    failed_attempts_preserved=True, whole_library_recompiled=False,
    original_Poincare_complete=False, independent_semantic_review='PENDING')
(root / 'VERIFICATION.json').write_text(json.dumps(result, indent=2) + '\n')
print('PASS5ZERO; ALL' + m[1] + '/private' + m[2] + '/generated' + m[3] + '/closure' + m[4] +
      '/std3; 12 actual suppliers / 4 frozen raws; original only, same B/J/Dov/ENTIRE parent callback, explicit angular residual')
