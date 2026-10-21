#!/usr/bin/env python3
"""Read source-bound kernel receipts, including every preserved failed attempt.

This does not invoke Git or rebuild dependencies. It verifies the current local
packet; Lean's all-owned metaprogram is the mathematical axiom/safety gate.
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
receipts = []
for p in sorted((root / 'build').glob('*.json')):
    if not re.fullmatch(r'.+-[0-9]{3}\.json', p.name):
        continue
    d = json.loads(p.read_text())
    assert d['environment_sha256'] in archives, p
    assert hashof(pathlib.Path(d['source_snapshot'])) == d['source_snapshot_sha256'], p
    assert d['source_snapshot_sha256'] == d['source_sha256'] == d['source_sha256_after'], p
    assert hashof(pathlib.Path(d['log_path'])) == d['log_sha256'], p
    assert d['command'][0] == config['lean'], p
    assert '-DautoImplicit=false' in d['command'], p
    assert '-DmaxHeartbeats=8000000' in d['command'], p
    assert not d['timed_out'], p
    receipts.append((p, d))

selected = {}
for source in sorted((root / 'source').glob('*.lean')):
    candidates = [(p, d) for p, d in receipts if d['module'] == source.stem
                  and d['exit_code'] == 0 and d['source_sha256'] == hashof(source)
                  and d['environment_sha256'] == env_hash]
    assert candidates, source
    p, d = candidates[-1]
    assert hashof(pathlib.Path(d['olean_path'])) == d['olean_sha256'], p
    assert 'warning:' not in pathlib.Path(d['log_path']).read_text(), p
    selected[source.stem] = {'receipt': str(p), 'receipt_sha256': hashof(p),
                             'source_sha256': d['source_sha256'],
                             'log': d['log_path'], 'olean_sha256': d['olean_sha256']}

audit_path = pathlib.Path(selected['AuditTransverseSphere']['log'])
audit_lines = audit_path.read_text().splitlines()
audit_rows = [s for s in audit_lines if s.startswith('AUDIT\t')]
module_counts = dict((s.split('\t')[1], int(s.split('\t')[2])) for s in audit_lines
                     if s.startswith('MODULE\t'))
math_modules = set(selected) - {'AuditCoordinateCheckpoint', 'AuditTransverseSphere'}
assert set(module_counts) == math_modules
assert len(audit_rows) == sum(module_counts.values()) == 54
assert len({s.split('\t')[1] for s in audit_rows}) == len(audit_rows)
assert 'COUNT\t54' in audit_lines

predecessor = workspace / 'research/git_codex/clean_sphere_arcs/source-manifest.json'
old = json.loads(predecessor.read_text())
checked = {p: h for p, h in old['files'].items()
           if p.startswith('research/git_codex/clean_sphere_arcs/')}
for p, h in checked.items():
    assert hashof(workspace / p) == h, p

version = subprocess.run([config['lean'], '--version'], check=True, text=True,
                         capture_output=True).stdout.strip()
assert '4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
result = {
    'task': 'CX-CODEX3-TRANSVERSE-SPHERE-FINITENESS',
    'status': 'AUTHOR_COMPILED; not independent review or integration acceptance',
    'verified_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'lean_version': version, 'lean_binary': config['lean'],
    'lean_binary_sha256': hashof(pathlib.Path(config['lean'])),
    'environment': str(config_path), 'environment_sha256': env_hash,
    'environment_archives_by_hash': archives,
    'selected_receipts': selected,
    'all_owned_gate': {'count': len(audit_rows), 'module_counts': module_counts,
                       'private_count': sum('private=true' in s for s in audit_rows),
                       'internal_count': sum('internal=true' in s for s in audit_rows),
                       'includes_names_outside_project_namespace': True,
                       'allowed_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
                       'safety': 'reject unsafe, partial, implementedBy, and owned axiom'},
    'current_successful_sources_have_zero_warnings': True,
    'total_preserved_attempts': len(receipts),
    'failed_receipts': [str(p) for p, d in receipts if d['exit_code'] != 0],
    'predecessor_integrity': {'manifest': str(predecessor),
                              'manifest_sha256': hashof(predecessor),
                              'verified_files': len(checked), 'mismatches': []},
    'remaining_inputs': ['actual same-W smooth injective sphere placement',
                         'actual common-tangent transversality for those sheets',
                         'two distinct common points when clean arcs are requested',
                         'original three-stratum regularity and named component SC for native disk consumer'],
    'remaining_deeper_scope': ['framed immersed Whitney disks', 'Whitney moves/DET',
                               'actual cancellation and same-W product'],
    'no_git_models_push_or_other_author_writes': True,
}
(root / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
print(f'PASS: ALL{len(audit_rows)}, {len(selected)} current source receipts, '
      f'{len(result["failed_receipts"])} preserved failed attempts, '
      f'{len(checked)} unchanged predecessor files')
