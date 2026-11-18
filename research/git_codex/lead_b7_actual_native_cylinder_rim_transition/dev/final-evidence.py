import hashlib
import json
import re
from pathlib import Path

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

report = Path('REPORT-20261119.md')
heading = '## Official receipts'
items = []
for source in sorted(Path('source').glob('*.lean')):
    name = source.stem
    attempts = sorted(Path('build').glob(f'{name}-*.json'))
    assert 1 <= len(attempts) <= 3, name
    receipt = json.loads(attempts[-1].read_text())
    assert receipt['exit_code'] == 0 and receipt['watchdog_kill'] is None, name
    assert 0 < receipt['elapsed_seconds'] <= 240, name
    assert 0 < receipt['peak_rss_kb'] <= 8 * 1024**2, name
    assert receipt['source_sha256'] == sha(source) == receipt['source_sha256_after'], name
    assert receipt['source_sha256'] == sha(receipt['source_snapshot']), name
    assert receipt['olean_sha256'] == sha(receipt['olean_path']), name
    assert receipt['log_sha256'] == sha(receipt['log_path']), name
    assert receipt['build_script_sha256'] == sha('environment/build.py'), name
    assert receipt['original_bindings_sha256'] == sha('environment/PLACEMENT-BINDINGS.json'), name
    assert receipt['environment_sha256'] == sha('environment/placement-environment.json'), name
    probes = [json.loads(path.read_text()) for path in Path('dev/runs').glob(f'{name}-*.json')]
    assert any(
        probe['exit_code'] == 0
        and probe['source_sha256'] == receipt['source_sha256']
        and probe['finished_at'] <= receipt['started_at']
        for probe in probes
    ), name
    items.append((name, attempts[-1], len(attempts), receipt))

audit_r = next(r for n, _, _, r in items if n == 'B7CylinderAudit')
audit = Path(audit_r['log_path']).read_text()
closure = re.search(r'^CLOSURE_PASS owned=(\d+) constants=(\d+) axioms=\[(.*?)\]$', audit, re.M)
assert closure
assert set(closure[3].split(', ')) == {'propext', 'Classical.choice', 'Quot.sound'}
types = audit.count('EXACT_TYPE_PASS ')
assert types == 13
suppliers = audit.count('SUPPLIER_PASS ')
with report.open('a') as out:
    out.write(f'{heading}\n\n')
    out.write('| Module | Receipt | Official invocations | Seconds | Peak KiB |\n')
    out.write('| --- | --- | ---: | ---: | ---: |\n')
    for name, path, count, receipt in items:
        out.write(f'| `{name}` | [{path.name}]({path}) | {count} | '
                  f'{receipt["elapsed_seconds"]:.2f} | {receipt["peak_rss_kb"]:,} |\n')
    out.write(f'\nEvery current source, archived source snapshot, build log and object matches its '
              f'official receipt. The final audit passed {types} exact types and {suppliers} original '
              f'supplier origins. It checked {closure[1]} owned constants and {closure[2]} '
              f'kernel dependency constants, with exactly `propext`, `Classical.choice` and '
              f'`Quot.sound`. The log records the inherited runtime overrides separately.\n\n')
    out.write('The exclusive author scope is handed back with the source, local objects and raw '
              'receipts together.\n')
print(f'{len(items)} modules source-bound and verified. {types} exact types, '
      f'{closure[1]} owned, {closure[2]} closure.')
