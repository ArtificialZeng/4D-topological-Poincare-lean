"""Read-only provenance checks; write evidence only beside this script."""
import hashlib
import json
from pathlib import Path
import subprocess

review = Path(__file__).resolve().parent
author = Path('/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_thm51_rows34_r2')
author_tree = author.parents[2]
commit = '370a4a596'
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
result = {'commit': commit, 'author_scope': str(author), 'modules': []}
for module in ['R34IntersectionDefs', 'R34Row3R2', 'R34Row4R2', 'R34R2Sanity']:
    source = author / 'source' / (module + '.lean')
    receipt = sorted((author / 'build').glob(module + '-*.json'))[-1]
    data = json.loads(receipt.read_text())
    frozen = subprocess.run(['git', 'show', commit + ':' + str(source.relative_to(author_tree))],
                            cwd=author_tree, capture_output=True, check=True).stdout
    checks = {
        'commit_matches': frozen == source.read_bytes(),
        'source_matches_receipt': digest(source) == data['source_sha256'],
        'snapshot_matches_receipt': digest(Path(data['source_snapshot'])) == data['source_snapshot_sha256'],
        'snapshot_matches_source': digest(Path(data['source_snapshot'])) == digest(source),
        'object_matches_receipt': digest(Path(data['olean_path'])) == data['olean_sha256'],
        'log_matches_receipt': digest(Path(data['log_path'])) == data['log_sha256'],
        'exit_zero': data['exit_code'] == 0,
    }
    if not all(checks.values()):
        raise RuntimeError((module, checks))
    result['modules'].append({'module': module, 'source': str(source), 'source_sha256': digest(source),
                              'receipt': str(receipt), 'checks': checks})
freeze = subprocess.run(['/usr/bin/shasum', '-a', '256', '-c', str(author / 'TARGET_FREEZE.sha256')],
                        cwd=author, capture_output=True, text=True, check=True)
result['freeze_check'] = freeze.stdout.strip().splitlines()
result['review_environment_sha256'] = digest(review / 'environment/environment.json')
result['review_receipts'] = []
for module in ['RevR2Checks', 'RevR2Audit']:
    receipt = sorted((review / 'build').glob(module + '-*.json'))[-1]
    data = json.loads(receipt.read_text())
    assert data['exit_code'] == 0 and data['watchdog_kill'] is None
    assert digest(review / 'source' / (module + '.lean')) == data['source_sha256']
    assert digest(Path(data['source_snapshot'])) == data['source_snapshot_sha256'] == data['source_sha256']
    assert digest(Path(data['olean_path'])) == data['olean_sha256']
    assert digest(Path(data['log_path'])) == data['log_sha256']
    result['review_receipts'].append(str(receipt))
(review / 'SOURCE_PROVENANCE.json').write_text(json.dumps(result, indent=2) + '\n')
print('PROVENANCE_PASS: 4 author modules, frozen commit and receipts; 2 independent official receipts')
