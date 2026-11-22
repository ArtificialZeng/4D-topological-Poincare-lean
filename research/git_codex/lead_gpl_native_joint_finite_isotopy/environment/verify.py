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
extra_path = root / 'environment/SUPPLIER-BINDINGS.json'
manifest = json.loads(manifest_path.read_text())
extras = json.loads(extra_path.read_text())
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
    require(obj == Path(r['olean_path']) and build.digest(obj) == r['olean_sha256'],
            f'Stale object {path}')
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
    for binding in manifest['bindings'] + extras['bindings']:
        module = binding['module']
        files = {k: Path(binding[k]) for k in ('source', 'olean', 'receipt')}
        for k, path in files.items():
            require(build.digest(path) == binding[k + '_sha256'], f'Changed {k} for {module}')
        candidates = [Path(p) / f'{module}.olean' for p in build.search
                      if (Path(p) / f'{module}.olean').is_file()]
        require(candidates == [files['olean']], f'Ambiguous imported object {module}')
        previous[module] = check_receipt(files['receipt'], module, files['source'], files['olean'],
                                         lean, owned=False)

    for name in ['GPLCoveredStageStatements', 'GPLCoveredStages', 'GPLPreparedTileNative',
                 'GPLCoveredPlanTrace', 'GPLFiniteCoveredPlan', 'GPLGlobalStatements', 'GPLIncidence',
                 'GPLRegular', 'GPLDiskRegular', 'GPLPaste', 'GPLGlobalLift', 'GPLCarrier',
                 'R34IntersectionDefs']:
        b = next(x for x in manifest['bindings'] + extras['bindings'] if x['module'] == name)
        source = Path(b['source'])
        relative = source.relative_to(source.parents[4]).as_posix()
        phase = ('covered_plan_integration' if source.is_relative_to(cwd) else 'round15')
        origin = (extras['intersection_defs_integration'] if name == 'R34IntersectionDefs'
                  else manifest[phase])
        for commit in (manifest['base'], origin):
            require(hashlib.sha256(git_blob(commit, relative)).hexdigest() == b['source_sha256'],
                    f'Commit/source mismatch for {name} at {commit}')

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

    audit_file = root / 'build' / owned['GPLJointPlanAudit']['receipt']
    audit = Path(json.loads(audit_file.read_text())['log_path']).read_text()
    gate = re.search(r'GPL_JOINT_PLAN_PASS OWNED (\d+) CLOSURE (\d+) AXIOMS (.*)', audit)
    require(gate and audit.count('GPL_JOINT_EXACT ') == 3 and audit.count('GPL_JOINT_USES ') == 3,
            'Missing exact type, supplier-use or safety result')
    summary = {'lean': version, 'lean_sha256': build.digest(Path(lean)), 'base': manifest['base'],
               'covered_plan_integration': manifest['covered_plan_integration'],
               'original_bindings_sha256': build.digest(manifest_path),
               'supplier_bindings_sha256': build.digest(extra_path),
               'imported_official_receipts': len(previous), 'official_modules': owned,
               'owned_constants_audited': int(gate[1]), 'closure_constants_audited': int(gate[2]),
               'axioms': ['propext', 'Classical.choice', 'Quot.sound']}
    (root / 'build/VERIFIED.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(f'{len(owned)} owned modules and {len(previous)} imported receipts verified. {gate[0]}')


if __name__ == '__main__':
    main()
