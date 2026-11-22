#!/usr/bin/env python3
"""Record all stage receipts and verify the exported overlay against the source audit."""
from datetime import datetime
from hashlib import sha256
import difflib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCOPE = HERE.parents[1]
MANIFEST = json.loads((HERE / 'manifest.json').read_text())
MARK = '## T2 build receipts'


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    attempts = []
    accepted = []
    changes = []
    for module in MANIFEST['order']:
        info = MANIFEST['modules'][module]
        original = Path(info['path'])
        assert digest(original) == info['sha256'], f'shared source changed: {module}'
        copy = (HERE / 'copies' / Path(*module.split('.'))).with_suffix('.lean')
        tree = sorted((HERE / 'runs' / module).glob('*/receipt.json'))
        if copy.is_file() and digest(copy) != info['sha256']:
            diff_path = HERE / 'runs' / module / 'copy.diff'
            diff_path.write_text(''.join(difflib.unified_diff(
                original.read_text().splitlines(keepends=True),
                copy.read_text().splitlines(keepends=True),
                fromfile=str(original), tofile=str(copy))))
            changes.append(f'- `{module}` changed in its [local copy]({diff_path.relative_to(SCOPE)}).')
        for file in tree:
            r = json.loads(file.read_text())
            assert digest(file.parent / 'source.lean.txt') == r['source_sha256']
            assert digest(file.parent / 'lean.log') == r['log_sha256']
            attempts.append((file, r))
            if r['exit_code'] == 0:
                obj = (HERE / 'union' / Path(*module.split('.'))).with_suffix('.olean')
                assert obj.is_file() and not obj.is_symlink(), f'missing staged object: {obj}'
                assert digest(obj) == r['object_sha256'], f'staged object changed: {module}'
                assert digest(copy) == r['source_sha256'], f'local source changed after build: {module}'
                accepted.append(r)
    elapsed = 0
    if attempts:
        start = min(datetime.fromisoformat(r['started_at']) for _, r in attempts)
        finish = max(datetime.fromisoformat(r['finished_at']) for _, r in attempts)
        elapsed = (finish - start).total_seconds()
    total = sum(r['seconds'] for _, r in attempts)
    stats = {'expected': len(MANIFEST['order']), 'staged': len(accepted),
             'attempts': len(attempts), 'summed_build_seconds': round(total, 1),
             'elapsed_seconds': round(elapsed, 1),
             'peak_rss_kib': max((r['peak_rss_kib'] for _,r in attempts), default=0)}
    (HERE / 'verified-summary.json').write_text(json.dumps(stats, indent=2) + '\n')
    doc = SCOPE / 'STAGING.md'
    text = doc.read_text().split('\n' + MARK, 1)[0].rstrip()
    text += f'''

{MARK}

The overlay is [dev/staging/union](dev/staging/union). It links the accepted DifferentialGeometry objects with their companion files and puts all staged objects next to them. The staged builds used the unchanged scope Lean binary, a limit of 600 seconds and 8 GiB per process, and a queue of at most two builds. The build never writes through the accepted-object links.

Verified {stats["staged"]}/{stats["expected"]} modules with {stats["attempts"]} attempts. Summed build time was {stats["summed_build_seconds"]:.1f} s. Elapsed time between the first start and the last completion was {stats["elapsed_seconds"]:.1f} s. Peak import or elaboration RSS was {stats["peak_rss_kib"]/1024:.0f} MiB.

| Module | Attempt | Status | Seconds | Peak RSS (MiB) | Receipt |
| --- | ---: | --- | ---: | ---: | --- |
'''
    for path, r in attempts:
        module = r['module']
        status = ('watchdog ' + r['watchdog_kill']) if r['watchdog_kill'] else f'exit {r["exit_code"]}'
        text += (f"| `{module}` | {r['attempt']} | {status} | {r['seconds']:.2f} | "
                 f"{r['peak_rss_kib']/1024:.0f} | [receipt]({path.relative_to(SCOPE)}) |\n")
    text += '\n### Local source changes\n\n'
    text += '\n'.join(changes) + '\n' if changes else 'All staged copies match the audited library sources byte for byte.\n'
    doc.write_text(text)
    print(json.dumps(stats))
    return int(stats['expected'] != stats['staged'])


if __name__ == '__main__':
    raise SystemExit(main())
