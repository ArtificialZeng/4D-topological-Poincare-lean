#!/usr/bin/env python3
"""Verify imported and owned Lean receipts against the actual source and objects."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
import build

root = build.root
manifest_path = root / 'environment/ORIGINAL-BINDINGS.json'
manifest = json.loads(manifest_path.read_text())
cwd = root.parents[2]


def require(predicate, message):
    if not predicate:
        raise SystemExit(message)


def git_blob(commit, path):
    return subprocess.check_output(['git', 'show', f'{commit}:{path}'], cwd=cwd)


def check_receipt(path, module, source, obj, lean, *, owned):
    r = json.loads(path.read_text())
    require(r['module'] == module and r['exit_code'] == 0 and r['watchdog_kill'] is None
            and not r.get('probe', False), f'Nonofficial receipt {path}')
    require(r['command'][0] == lean and '-DmaxHeartbeats=8000000' in r['command'],
            f'Wrong compiler or heartbeat limit {path}')
    if owned:
        require('-M' in r['command'] and r['command'][r['command'].index('-M') + 1] == '8192',
                f'Wrong memory option {path}')
    wall = r.get('elapsed_seconds')
    if wall is None:
        from datetime import datetime
        wall = (datetime.fromisoformat(r['finished_at']) -
                datetime.fromisoformat(r['started_at'])).total_seconds()
    require(0 < r['peak_rss_kb'] <= 8 * 1048576 and 0 < wall <= 240,
            f'Wall or memory bound {path}')
    src = build.digest(source)
    require(src == r['source_sha256'] == r['source_sha256_after'] == r['source_snapshot_sha256']
            == build.digest(Path(r['source_snapshot'])), f'Stale source {path}')
    author_obj = Path(r['olean_path'])
    require(build.digest(author_obj) == build.digest(obj) == r['olean_sha256'],
            f'Stale object {path}')
    if owned:
        require(obj == author_obj, f'Wrong output path {path}')
    require(build.digest(Path(r['log_path'])) == r['log_sha256']
            and build.digest(Path(r['environment'])) == r['environment_sha256'], f'Stale evidence {path}')
    if owned:
        require(r['original_bindings_sha256'] == build.digest(manifest_path)
                and r['build_script_sha256'] == build.digest(root / 'environment/build.py'),
                f'Wrong build environment {path}')
    return {'receipt': path.name, 'seconds': round(wall, 3), 'peak_rss_kib': r['peak_rss_kb'],
            'source_sha256': src, 'olean_sha256': r['olean_sha256'], 'log_sha256': r['log_sha256']}


def main():
    build.verify_bindings()
    lean = build.config['lean']
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    require('version 4.35.0' in version, version)
    previous = {}
    for binding in manifest['bindings']:
        module = binding['module']
        files = {k: Path(binding[k]) for k in ('source', 'olean', 'receipt')}
        for k, path in files.items():
            require(build.digest(path) == binding[k + '_sha256'], f'Changed {k} for {module}')
        candidates = [Path(p) / f'{module}.olean' for p in build.search
                      if (Path(p) / f'{module}.olean').is_file()]
        require(candidates == [files['olean']], f'Ambiguous imported object {module}')
        previous[module] = check_receipt(files['receipt'], module, files['source'], files['olean'],
                                         lean, owned=False)

    round14 = '48262886cfb1dff0deef5fab647fa62983453414'
    inputs = {b['module']: b for b in manifest['bindings']}
    for names, commit in [
        (('GPLGlobalStatements', 'GPLUpdate', 'GPLPaste'), manifest['round15']),
        (('GPLGlobalResult', 'GPLJointPlanStatements', 'GPLScheduledFrames', 'GPLScheduledSmooth',
          'GPLJointCoveredPlan', 'GPLCompositeChartSmall', 'GPLFiniteNativeHits'),
         manifest['accepted_gpl']),
        (('CylSGauge', 'CylSMaps', 'CylSHomeo', 'R4DStatements'), round14),
        (('GPLCompactWindowSupply', 'GPLRow4CompressionWindows'), manifest['accepted_windows']),
        (('R34Row3',), '359776b58d3da3034b0e331d8a5152cd9f1078a4'),
        (('GPLCompressionSource', 'GPLCompressionMeridian', 'GPLCompressionReads',
          'GPLCompressionSmoothTrace'), manifest['accepted_seam']),
        (('GPLCompressionRoundingProfile', 'GPLCompressionRoundingBands', 'GPLCompressionNormalTube',
          'GPLCompressionRoundedHomotopy'), manifest['accepted_rounding']),
        (('R34Carrier', 'R34Transfer', 'Row3Caps', 'Row3Output'),
         '359776b58d3da3034b0e331d8a5152cd9f1078a4'),
        (('R3v2Transfer',), 'd70cd3e83e8028a6d52330495d0da09eedcb93ba'),
        (('GPLOriginalInwardTorusStrip','GPLOriginalCapInwardCollar',
          'GPLOriginalCollaredCompression','GPLCollaredTubeExtension'), manifest['accepted_collar']),
        (('GPLRow3OutwardTube','GPLRow3OutwardTubeAudit'), manifest['accepted_outward']),
    ]:
        for name in names:
            for key in ('source', 'receipt'):
                path = Path(inputs[name][key])
                relative = path.relative_to(path.parents[4]).as_posix()
                require(hashlib.sha256(git_blob(commit, relative)).hexdigest()
                        == inputs[name][key + '_sha256'], f'Commit/{key} mismatch for {name}')
    native_path = root / 'environment/NATIVE-BINDINGS.json'
    native = json.loads(native_path.read_text())
    for binding in native:
        relative = Path(binding['module'].replace('.', '/') + '.olean')
        selected = next((Path(p) / relative for p in build.search
                         if (Path(p) / relative).is_file()), None)
        require(selected is not None and selected == Path(binding['selected_object'])
                and selected.resolve() == Path(binding['object']),
                f"Changed supplier search path for {binding['module']}")
        for key in ('source', 'object', 'evidence'):
            require(build.digest(Path(binding[key])) == binding[key + '_sha256'],
                    f"Changed supplier {key} for {binding['module']}")
        if binding['module'].startswith('Poincare4D.'):
            source = 'stable435/formal/' + str(relative.with_suffix('.lean'))
            require(hashlib.sha256(git_blob(manifest['base'], source)).hexdigest()
                    == binding['source_sha256'], f"Frozen source mismatch for {binding['module']}")
        elif binding['evidence_kind'] == 'author receipt':
            check_receipt(Path(binding['evidence']), binding['module'], Path(binding['source']),
                          Path(binding['object']), lean, owned=False)
    if '--inputs-only' in sys.argv[1:]:
        print(f'Pinned inputs verified: {len(previous)}; {version}')
        return

    owned = {}
    for source in sorted((root / 'source').glob('*.lean')):
        module = source.stem
        candidates = sorted((root / 'build').glob(f'{module}-*.json'), reverse=True)
        require(bool(candidates), f'Missing official receipt for {module}')
        owned[module] = check_receipt(candidates[0], module, source,
                                      root / 'objects' / f'{module}.olean', lean, owned=True)

    audit_file = root / 'build' / owned['GPLRow3InwardRoundingAudit']['receipt']
    audit = Path(json.loads(audit_file.read_text())['log_path']).read_text()
    gate = re.search(r'GPL_ROW3_INWARD_ROUNDING_PASS OWNED (\d+) CLOSURE (\d+) AXIOMS (.*)', audit)
    require(gate and audit.count('ROUND_STD3 ') == 7 and audit.count('ROUND_USES ') == 7,
            'Missing exact type, supplier-use or safety result')
    summary = {'lean': version, 'lean_sha256': build.digest(Path(lean)), 'base': manifest['base'],
               'accepted_gpl': manifest['accepted_gpl'],
               'accepted_windows': manifest['accepted_windows'],
               'accepted_seam': manifest['accepted_seam'],
               'accepted_rounding': manifest['accepted_rounding'],
               'accepted_collar': manifest['accepted_collar'],
               'accepted_outward': manifest['accepted_outward'],
               'native_bindings_sha256': build.digest(native_path),
               'native_supplier_count': len(native),
               'original_bindings_sha256': build.digest(manifest_path),
               'imported_official_receipts': len(previous), 'official_modules': owned,
               'owned_constants_audited': int(gate[1]), 'closure_constants_audited': int(gate[2]),
               'axioms': ['propext', 'Classical.choice', 'Quot.sound']}
    (root / 'build/VERIFIED.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(f'{len(owned)} owned modules and {len(previous)} imported receipts verified. {gate[0]}')


if __name__ == '__main__':
    main()
