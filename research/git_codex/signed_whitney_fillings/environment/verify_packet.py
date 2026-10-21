#!/usr/bin/env python3
"""Verify this scope's source-bound receipts and the selected read-only suppliers.

No Git, dependency rebuild, predecessor audit, or writes outside this scope.
The Lean all-owned metaprogram is the actual mathematical axiom/safety gate.
"""
import datetime
import hashlib
import json
import pathlib
import re
import subprocess

root = pathlib.Path(__file__).resolve().parent.parent
workspace = root.parents[2]
hashof = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
config_path = root / 'environment/environment.json'
config = json.loads(config_path.read_text())
env_hash = hashof(config_path)
archives = {hashof(p): str(p) for p in (root / 'environment').glob('environment*.json')}
attempts = []
for p in sorted((root / 'build').glob('*.json')):
    if not re.fullmatch(r'.+-[0-9]{3}\.json', p.name):
        continue
    d = json.loads(p.read_text())
    assert d['environment_sha256'] in archives, p
    assert hashof(pathlib.Path(d['source_snapshot'])) == d['source_snapshot_sha256'], p
    assert d['source_snapshot_sha256'] == d['source_sha256'] == d['source_sha256_after'], p
    assert hashof(pathlib.Path(d['log_path'])) == d['log_sha256'], p
    assert d['command'][0] == config['lean'], p
    assert '-DautoImplicit=false' in d['command'] and '-DmaxHeartbeats=8000000' in d['command'], p
    attempts.append((p, d))

selected = {}
for source in sorted((root / 'source').glob('*.lean')):
    candidates = [(p, d) for p, d in attempts if d['module'] == source.stem
                  and d['exit_code'] == 0 and d['source_sha256'] == hashof(source)
                  and d['environment_sha256'] == env_hash]
    assert candidates, source
    p, d = candidates[-1]
    assert not d['timed_out'], p
    assert hashof(pathlib.Path(d['olean_path'])) == d['olean_sha256'], p
    assert 'warning:' not in pathlib.Path(d['log_path']).read_text(), p
    selected[source.stem] = {'receipt': str(p), 'receipt_sha256': hashof(p),
                             'source_sha256': d['source_sha256'],
                             'log': d['log_path'], 'olean_sha256': d['olean_sha256']}

# Both final Target files are byte-identical to their FIRST pre-proof freezes.
target_freezes = {}
for m in ['ActualIntersectionLabelTarget', 'SignedWhitneyFillingsTarget']:
    snapshot = root / 'build' / f'{m}-001.source.lean.txt'
    assert hashof(root / 'source' / f'{m}.lean') == hashof(snapshot)
    target_freezes[m] = {'first_snapshot': str(snapshot), 'sha256': hashof(snapshot)}

audit_lines = pathlib.Path(selected['AuditSimultaneousSignedWhitney']['log']).read_text().splitlines()
rows = [s for s in audit_lines if s.startswith('AUDIT\t')]
module_counts = dict((s.split('\t')[1], int(s.split('\t')[2])) for s in audit_lines
                     if s.startswith('MODULE\t'))
infrastructure = {'AuditCanonicalLabels', 'AuditSignedWhitneyFillings', 'AuditSimultaneousSignedWhitney'}
assert set(module_counts) == set(selected) - infrastructure
assert len(rows) == sum(module_counts.values()) == 35
assert len({s.split('\t')[1] for s in rows}) == len(rows)
assert 'COUNT\t35' in audit_lines
required = {'Poincare4D.SignedWhitneyFillings.signedWhitneyFillingsFinalTarget_holds',
            'Poincare4D.SignedWhitneyFillings.native_signed_whitney_final',
            'Poincare4D.SignedWhitneyFillings.actual_label_eq_any_choices',
            'Poincare4D.SignedWhitneyFillings.fill_chosen_actual_arcs'}
assert required <= {s.split('\t')[1] for s in rows}

# Check only selected source identities; do not rebuild/re-audit predecessors.
old_sources = {}
for scope, modules in {
    'whiskered_whitney_nullhomotopy': ['WhiskeredLabelTarget', 'SimplyConnectedSourceComparison',
        'SphereArcLift', 'WhiskeredSphereTarget', 'WhiskeredWhitneyConsumer', 'WhitneyCircleLoopAdapter'],
    'clean_sphere_arcs': ['CleanSphereArcsTarget', 'CleanSphereSheetArcs'],
}.items():
    manifest_path = workspace / 'research/git_codex' / scope / 'source-manifest.json'
    manifest = json.loads(manifest_path.read_text())
    for m in modules:
        rel = f'research/git_codex/{scope}/source/{m}.lean'
        assert hashof(workspace / rel) == manifest['files'][rel], rel
        old_sources[rel] = manifest['files'][rel]

cli4 = json.loads((root / 'CLI4_SUPPLIER.json').read_text())
for d in cli4['selected_receipts']:
    assert hashof(pathlib.Path(d['receipt'])) == d['receipt_sha256']
    source = pathlib.Path(d['receipt']).parent.parent / 'source' / f'{d["module"]}.lean'
    assert hashof(source) == d['source_sha256'], source
    assert hashof(pathlib.Path(d['olean_path'])) == d['olean_sha256']

ds_receipt = pathlib.Path('/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/'
                          'DS-204-group-ring-sign-pairing/build/GroupRingSignPairing-002.json')
ds = json.loads(ds_receipt.read_text())
ds_source = ds_receipt.parent.parent / 'GroupRingSignPairing.lean'
assert ds['exit_code'] == 0 and hashof(ds_source) == ds['source_sha256']
assert hashof(pathlib.Path(ds['olean_path'])) == ds['olean_sha256']

version = subprocess.run([config['lean'], '--version'], check=True, capture_output=True, text=True).stdout.strip()
assert '4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
result = {
    'task': 'CX-CODEX3-SIGNED-WHITNEY-FILLINGS',
    'status': 'AUTHOR_COMPILED_CP1_CP2_CP3_FINAL; no independent review/integration acceptance claimed',
    'verified_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'lean_version': version, 'lean_binary': config['lean'],
    'lean_binary_sha256': hashof(pathlib.Path(config['lean'])),
    'environment': str(config_path), 'environment_sha256': env_hash,
    'environment_archives_by_hash': archives,
    'selected_receipts': selected, 'original_target_bytes_verified': target_freezes,
    'all_owned_gate': {'count': len(rows), 'module_counts': module_counts,
        'private_count': sum('private=true' in s for s in rows),
        'internal_count': sum('internal=true' in s for s in rows),
        'allowed_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
        'safety': 'reject unsafe, partial, implementedBy, and owned axiom'},
    'current_successful_sources_have_zero_warnings': True,
    'total_preserved_attempts': len(attempts),
    'failed_receipts': [str(p) for p, d in attempts if d['exit_code'] != 0],
    'selected_read_only_predecessor_sources_verified': old_sources,
    'CLI4_actual_supplier_consumed': cli4,
    'DS204_actual_supplier_consumed': {'receipt': str(ds_receipt),
        'receipt_sha256': hashof(ds_receipt), 'source_sha256': ds['source_sha256'],
        'olean_path': ds['olean_path'], 'olean_sha256': ds['olean_sha256']},
    'remaining_inputs': ['original continuous injective sphere sheet placement in the actual working space',
        'finite actual intersection and fixed actual whiskers',
        'actual sign function with all signs ±1',
        'TRUE zero of the signed sum in the actual based-group Finsupp ring'],
    'remaining_deeper_scope': ['geometric sign/whisker/group-ring comparison and actual vanishing',
        'geometric dual spheres', 'immersed/framed/embedded Whitney disks and interior separation',
        'Whitney moves, DET formalization, geometric cancellation and final same-W product'],
    'whole_circle_boundary_ranges_pairwise_disjoint': True,
    'disk_interiors_disjoint_claimed': False,
    'no_git_models_push_foreign_writes_or_dependency_reaudits': True,
}
(root / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
print(f'PASS: ALL{len(rows)}, {len(selected)} current source receipts, '
      f'{len(result["failed_receipts"])} preserved failure(s); actual DS204 + CLI4 consumed; '
      f'{len(old_sources)} selected predecessor source identities unchanged')
