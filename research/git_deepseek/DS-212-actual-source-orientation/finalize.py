from pathlib import Path
import hashlib, json, re
from datetime import datetime, timezone

p = Path(__file__).resolve().parent
root = p.parents[2]
sha = lambda x: hashlib.sha256(x.read_bytes()).hexdigest()
mods = ['SourceOrientationTarget', 'SourceOrientationCore',
        'SourceOrientationConsumers', 'AuditSourceOrientation']
f = json.loads((p / 'TARGET_FREEZE.json').read_text())
assert sha(p / f['source']) == f['sha256'], 'Frozen raw target changed'
assert sha(p / f['successful_receipt']) == f['receipt_sha256'], 'Frozen target receipt changed'
assert sha(p / 'environment.json') == f['environment_sha256'], 'Frozen environment changed'
prep = json.loads((p / 'PREPARATION.json').read_text())
for name, digest in prep['frozen_harness_sha256'].items():
    assert sha(p / name) == digest, 'Frozen harness changed: ' + name
pins = json.loads((p / 'SUPPLIER_PINS.json').read_text())
for item in pins['files']:
    assert sha(Path(item['path'])) == item['sha256'], 'Named supplier changed: ' + item['path']
actual = {str(x.relative_to(p)) for x in p.rglob('*.lean') if 'objects' not in x.relative_to(p).parts}
assert actual == {m + '.lean' for m in mods}, 'Unexpected unaudited Lean source: ' + repr(actual)
rs = []
for m in mods:
    candidates = [(x, json.loads(x.read_text())) for x in sorted((p / 'build').glob(m + '-*.json'))]
    candidates = [(x, r) for x, r in candidates if r.get('exit_code') == 0
                  and r.get('source_sha256') == sha(p / (m + '.lean'))
                  and r.get('source_sha256_after') == r.get('source_sha256')
                  and r.get('source_snapshot_sha256') == r.get('source_sha256')]
    assert candidates, m + ' lacks successful current compile'
    path, r = candidates[-1]
    for name, key in [('log_path', 'log_sha256'), ('olean_path', 'olean_sha256'),
                      ('source_snapshot', 'source_snapshot_sha256')]:
        assert sha(Path(r[name])) == r[key], m + ' evidence bytes changed: ' + name
    assert r['source_snapshot_sha256'] == r['source_sha256']
    assert r['environment_sha256'] == r['environment_sha256_after'] == sha(p / 'environment.json')
    assert sha(Path(r['environment_snapshot'])) == r['environment_sha256']
    assert r['wrapper_sha256'] == sha(p / 'build.py')
    assert r['command'][0] == json.loads((p / 'environment.json').read_text())['lean']
    assert Path(r['cwd']).resolve() == p
    assert not re.search(r"declaration uses ['\"]sorry['\"]|\bsorryAx\b", Path(r['log_path']).read_text())
    rs.append((path, r))
audit = Path(rs[-1][1]['log_path']).read_text()
for marker in ['EXACT_FROZEN_MAIN_AND_EXPANDED_TYPES_PASS',
               'UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS', 'AUDIT_ZERO_DECLARATIONS']:
    assert marker in audit, 'Missing gate: ' + marker
count = int(re.search(r'^COUNT\t([0-9]+)$', audit, re.M).group(1))
rows = [line.split('\t') for line in audit.splitlines() if line.startswith('AUDIT\t')]
assert len(rows) == count and len({row[2] for row in rows}) == count
modules = {m: int(n) for m, n in re.findall(r'^MODULE\t([^\t]+)\t([0-9]+)$', audit, re.M)}
assert set(modules) == set(mods[:-1]) and sum(modules.values()) == count
for name in ['REPORT.md', 'HANDOFF.json']:
    assert (p / name).is_file(), 'Missing honest handoff ' + name
json.loads((p / 'HANDOFF.json').read_text())
v = {'task': 'DS-212-ACTUAL-SOURCE-ORIENTATION', 'status': 'AUTHOR_COMPILED_EXACT_STD3_SAFETY',
     'theorem': 'Poincare4D.ActualSourceOrientation.actualSourceOrientationTarget_holds',
     'all_owned': count, 'owned_modules': modules, 'audit_owned_declarations': 0,
     'private_count': sum(row[3] == 'true' for row in rows),
     'internal_generated_count': sum(row[4] == 'true' for row in rows),
     'accepted_receipt_warning_count': sum(len(re.findall(r'\.lean:\d+:\d+: warning:', Path(r['log_path']).read_text())) for _, r in rs),
     'formal_original_poincare_complete': False, 'human_semantic_review': 'NOT_REVIEWED',
     'successful_receipts': [str(x.relative_to(p)) for x, _ in rs],
     'compiled_source_sha256': {m + '.lean': sha(p / (m + '.lean')) for m in mods},
     'frozen_target_sha256': f['sha256'], 'environment_sha256': sha(p / 'environment.json'),
     'finished_at': datetime.now(timezone.utc).isoformat(),
     'attribution': 'Codex froze target, exact expanded consumer and administrative harness; DeepSeek authors only the actual source fderiv/determinant proof.',
     'limits': ['Only actual oldSource local orientation; no full circleFrontier orientation or relative Euler excision proved here', 'No new native insertion or full Whitney framing comparison proved in this task',
                'No infinite Casson standardness, DET or Poincare completion']}
(p / 'FINAL_VERIFICATION.json').write_text(json.dumps(v, indent=2) + '\n')
files = sorted(x for x in p.rglob('*') if x.is_file()
               and not any(y in ('objects', 'scratch', '__pycache__') for y in x.relative_to(p).parts)
               and x.name not in ('READY_FOR_COMMIT.json', '.gitignore'))
assert len(files) + 1 <= 64, (len(files), 'Preserve all attempts; report manifest limit to root')
manifest = {'source_files': {str((p / (m + '.lean')).relative_to(root)): sha(p / (m + '.lean')) for m in mods},
            'files': [str(x.relative_to(root)) for x in files] + [str((p / 'READY_FOR_COMMIT.json').relative_to(root))],
            'build': {**rs[-1][1], 'inherited_commits': json.loads((p / 'SUPPLIER_PINS.json').read_text())['inherited_commits']},
            'next_step': 'Use the genuine oldSource positive determinant in the separate original circleFrontier orientation and prescribed relative Euler excision; neither global theorem is claimed here.'}
(p / 'READY_FOR_COMMIT.json').write_text(json.dumps(manifest, indent=2) + '\n')
print('READY', len(files) + 1, 'files ALL', count, 'EXACT STD3 SAFETY')
