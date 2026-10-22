"""Read only the selected 12 owned receipts and eight named direct bindings.

No compiler invocation, dependency enumeration, or foreign write. An optional
author commit binds the selected owned source/receipt/log bytes to Git.
"""
import datetime
import hashlib
import json
import pathlib
import subprocess
import sys

OWN = pathlib.Path(__file__).resolve().parent
REPO = pathlib.Path('/Users/zeng/Lean4D-worktrees/codex')
SCOPE = REPO / 'research/git_codex/actual_plumbing_collision_classification'


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def bound(path, expected):
    actual = sha(path)
    assert actual == expected, (str(path), expected, actual)
    return {'path': str(path), 'sha256': actual}


def load(path):
    return json.loads(pathlib.Path(path).read_text())


v = load(SCOPE / 'build/VERIFICATION.json')
env = load(SCOPE / 'environment/environment.json')
paths = [pathlib.Path(p) for p in env['LEAN_PATH'].split(':')]
commit = sys.argv[1] if len(sys.argv) > 1 else None
metadata_commit = sys.argv[2] if len(sys.argv) > 2 else None
if commit:
    commit = subprocess.check_output(
        ['git', 'rev-parse', commit + '^{commit}'], cwd=REPO, text=True).strip()


def git_binding(path, ref=None):
    ref = ref or commit
    if ref is None:
        return None
    rel = pathlib.Path(path).relative_to(REPO).as_posix()
    b = subprocess.check_output(['git', 'show', f'{ref}:{rel}'], cwd=REPO)
    assert hashlib.sha256(b).hexdigest() == sha(path), ('git binding', rel)
    return {'commit': ref, 'path': rel}


def selected_object(module):
    rel = pathlib.Path(*module.split('.')).with_suffix('.olean')
    return next(p / rel for p in paths if (p / rel).is_file())


def receipt_binding(path, expected):
    record = bound(path, expected)
    r = load(path)
    assert r['exit_code'] == 0 and not r['timed_out'], path
    src = next(x for x in r['command'] if x.endswith('.lean'))
    source = bound(src, r['source_sha256'])
    assert r['source_sha256_after'] == source['sha256']
    snapshot = bound(r['source_snapshot'], r['source_snapshot_sha256'])
    assert snapshot['sha256'] == source['sha256']
    obj = bound(r['olean_path'], r['olean_sha256'])
    selected = selected_object(r['module'])
    assert sha(selected) == obj['sha256'], ('first selected object', selected)
    log = bound(r['log_path'], r['log_sha256'])
    environment = bound(r.get('environment_snapshot') or r['environment'],
                        r['environment_sha256'])
    warnings = [line for line in pathlib.Path(r['log_path']).read_text().splitlines()
                if 'warning:' in line]
    return {'module': r['module'], 'receipt': record, 'source': source,
            'source_snapshot': snapshot, 'object': obj,
            'first_selected_object': str(selected), 'log': log,
            'environment': environment, 'warnings': warnings,
            'exit_code': 0, 'started_at': r['started_at'],
            'finished_at': r['finished_at'], 'timeout_seconds': r.get('timeout_seconds'),
            'peak_rss_bytes': r.get('peak_rss_bytes'),
            'live_rss_cap_enforced': r.get('live_rss_cap_enforced')}


owned = []
for name, row in v['current_successful_receipts'].items():
    x = receipt_binding(row['receipt'], row['receipt_sha256'])
    assert x['module'] == name
    assert x['source']['sha256'] == row['source_sha256']
    assert x['object']['sha256'] == row['olean_sha256']
    assert x['timeout_seconds'] == 240
    assert x['peak_rss_bytes'] < 6 * 1024**3
    assert x['live_rss_cap_enforced'] is False
    x['git_bindings'] = [git_binding(x[k]['path']) for k in
                         ['source', 'receipt', 'source_snapshot', 'log']]
    owned.append(x)
assert len(owned) == 12

direct = []
for x in v['named_API_bindings']:
    bound(x['source']['path'], x['source']['sha256'])
    bound(x['selected_object']['path'], x['selected_object']['sha256'])
    r = x['matching_receipts'][0]
    y = receipt_binding(r['path'], r['sha256'])
    assert y['source']['sha256'] == x['source']['sha256']
    assert y['object']['sha256'] == x['selected_object']['sha256']
    y['role'] = x['role']
    direct.append(y)
assert len(direct) == 8

freezes = []
for file in ['TARGET_FREEZE.json', 'RAW_TARGET_FREEZE.json', 'QUOTIENT_TARGET_FREEZE.json']:
    f = load(SCOPE / file)
    bound(f['source'], f['source_sha256'])
    bound(f['target_receipt'], f['target_receipt_sha256'])
    r = load(f['target_receipt'])
    assert r['exit_code'] == 0 and r['source_sha256'] == f['source_sha256']
    freezes.append({'path': str(SCOPE / file), 'sha256': sha(SCOPE / file),
                    'frozen_at': f['frozen_at'], 'source_sha256': f['source_sha256']})

audit = next(x for x in owned if x['module'] == 'PlumbingCollisionAudit')
lines = pathlib.Path(audit['log']['path']).read_text().splitlines()
assert 'COUNT\t43' in lines
assert 'PLUMBING_COLLISION_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in lines
decls = [x.split('\t') for x in lines if x.startswith('AUDIT\t')]
current = [x.split('\t') for x in lines if x.startswith('AUDIT_CURRENT\t')]
assert len(decls) + len(current) == 43
private = sum(x[-3] == 'true' for x in decls + current)
internal = sum(x[-2] == 'true' for x in decls + current)
assert private == 0 and internal == 11

docs = []
for file in ['REPORT.md', 'HANDOFF_FINAL.json', 'build/VERIFICATION.json',
             'ARTIFACTS.json', 'build/PACKET_CHECK.json']:
    p = SCOPE / file
    if file in ['ARTIFACTS.json', 'build/PACKET_CHECK.json']:
        rel = p.relative_to(REPO).as_posix()
        ref = metadata_commit or commit
        present = ref and subprocess.run(
            ['git', 'cat-file', '-e', f'{ref}:{rel}'], cwd=REPO,
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
        binding = git_binding(p, ref) if present else None
        status = 'GIT_BOUND' if present else 'LIVE_SEALED_METADATA_NOT_IN_AUTHOR_COMMIT'
    else:
        binding = git_binding(p)
        status = 'GIT_BOUND' if commit else 'AWAITING_AUTHOR_COMMIT'
    docs.append({'path': str(p), 'sha256': sha(p), 'git_binding': binding,
                 'status': status})

result = {'status': 'PASS', 'checked_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'author_commit': commit, 'git_binding_complete': commit is not None,
          'metadata_commit': metadata_commit,
          'owned_bindings': owned, 'named_direct_bindings': direct,
          'freeze_bindings': freezes, 'author_document_bindings': docs,
          'gate': {'owned_modules': 12, 'declarations': 43, 'private': private,
                   'internal_generated': internal, 'std3_safety': 'REUSED_PASS',
                   'accepted_build_warning_count': sum(len(x['warnings']) for x in owned),
                   'audit_warning_count': len(audit['warnings'])},
          'compiler_identity_from_author_receipts': v['official_compiler'],
          'max_post_exit_peak_rss_bytes': max(x['peak_rss_bytes'] for x in owned),
          'live_rss_cap_enforced': False, 'wall_timeout_seconds': 240,
          'historical_failures_preserved_by_author': v['failure_receipts'],
          'predecessor_179_entries': 'Author verification reused; not rehashed here',
          'compiler_invoked': False, 'dependency_bank_scanned': False}
(OWN / 'SELECTED_BINDINGS.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'status': result['status'], 'author_commit': commit,
                  'owned': len(owned), 'direct': len(direct), 'gate': result['gate']}))
