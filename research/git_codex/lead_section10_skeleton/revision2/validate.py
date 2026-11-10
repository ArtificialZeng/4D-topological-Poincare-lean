#!/usr/bin/env python3
"""R2 source/receipt/preservation checks only; original theorem INCOMPLETE."""
import datetime
import hashlib
import json
import pathlib
import re
import subprocess

ROOT = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
baseline = json.loads((ROOT / 'revision2/R1_PRESERVATION.json').read_text())
for name, digest in baseline['files'].items():
    p = ROOT / name
    assert p.is_file() and sha(p) == digest, 'R1 changed: ' + name
modules = ['Section10ControlR2', 'Section10PairingR2', 'Section10GeometryR2',
           'Section10SkeletonTargetR2', 'Section10SkeletonR2', 'Section10SkeletonAuditR2']
accepted = []
all_attempts = []
for module in modules:
    receipts = sorted((ROOT / 'build').glob(module + '-*.json'))
    assert receipts, module + ' not built'
    ds = [json.loads(p.read_text()) for p in receipts]
    assert sum(d['exit_code'] != 0 for d in ds) < 3, module + ' struck out'
    d = ds[-1]
    p = receipts[-1]
    source = ROOT / 'source' / (module + '.lean')
    assert d['exit_code'] == 0 and d['watchdog_kill'] is None, str(p)
    assert sha(source) == d['source_sha256'] == d['source_sha256_after']
    assert sha(pathlib.Path(d['source_snapshot'])) == d['source_snapshot_sha256'] == sha(source)
    assert sha(pathlib.Path(d['olean_path'])) == d['olean_sha256']
    assert sha(pathlib.Path(d['log_path'])) == d['log_sha256']
    assert sha(ROOT / 'environment/environment.json') == d['environment_sha256']
    body = source.read_text()
    assert 'INCOMPLETE' in body
    assert not re.search(r'\b(sorry|admit)\b|^\s*axiom\s', body, re.M), module
    log = pathlib.Path(d['log_path']).read_text()
    assert 'warning: declaration uses' not in log
    accepted.append({'module': module, 'receipt': str(p.relative_to(ROOT)),
                     'receipt_sha256': sha(p), 'source_sha256': sha(source),
                     'olean_sha256': d['olean_sha256'], 'exit_code': 0,
                     'peak_rss_kb': d['peak_rss_kb']})
    all_attempts += [{'receipt': str(p0.relative_to(ROOT)), 'exit_code': d0['exit_code']}
                     for p0, d0 in zip(receipts, ds)]
audit = pathlib.Path(ds[-1]['log_path']).read_text()
assert 'SECTION10_R2_ALL_OWNED_SAFE_STD3_PASS' in audit
assert audit.count('NODE_R2 Poincare4D.Section10SkeletonR2.') == 11
count = int(re.search(r'R2_ALL_OWNED_COUNT (\d+)', audit).group(1))
e = json.loads((ROOT / 'environment/environment.json').read_text())
version = subprocess.run([e['lean'], '--version'], capture_output=True, text=True, check=True).stdout.strip()
assert 'version 4.35.0' in version
summary = {
    'status': 'COMPILED_R2_CONDITIONAL_STATEMENTS_DESIGN_OPEN',
    'original_theorem_complete': False,
    'no_geometric_node_proved': True,
    'supplier_contracts': {'lead_triad_interface': 'EXTERNAL_OPEN',
                           'lead_threading_contract': 'EXTERNAL_OPEN'},
    'preserved_r1_files': len(baseline['files']),
    'r1_files_unchanged': True,
    'all_owned_r2_declarations_audited': count,
    'node_solver_statements_printed': 11,
    'lean_version': version,
    'scope': str(ROOT),
    'validated_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'accepted': accepted,
    'all_official_attempts': all_attempts,
    'docs': {name: sha(ROOT / name) for name in ['SKELETON_R2.md', 'revision2/REPORT.md',
                                              'revision2/HANDOFF.md']},
    'review_sha256': sha(pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_skeleton/REVIEW.md')),
    'candidate_source_sha256': sha(pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_casson_target/CandidateTargets.lean')),
}
(ROOT / 'revision2/VALIDATION_R2.json').write_text(json.dumps(summary, indent=2) + '\n')
print('R2_HASH_RECEIPT_R1_PRESERVATION_PASS', len(baseline['files']), count, 'ORIGINAL_THEOREM_INCOMPLETE')
