#!/usr/bin/env python3
"""Verify the original suppliers and expose only the observed import graph."""
from datetime import datetime
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
workspace = root.parents[2]
config_file = root/'environment/environment.json'
manifest_file = root/'environment/ORIGINAL-BINDINGS.json'
graph_file = root/'environment/import-resolution.json.gz'
overlay = root/'objects/imports'
read = lambda p: json.loads(p.read_bytes())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
record = lambda p: {'path': str(p), 'sha256': sha(p)}
config = read(config_file)
core = Path(config['lean']).parents[1]/'lib/lean'


def companions(path):
    return (path, Path(f'{path}.private'), Path(f'{path}.server'),
            path.with_suffix('.ir'), path.with_suffix('.ir.sig'))


def git_check(path, commit, repo=workspace, rel=None):
    if rel is None:
        rel = Path(*path.parts[path.parts.index('research'):])
    content = subprocess.check_output(['git', '-C', str(repo), 'show', f'{commit}:{rel}'])
    assert content == path.read_bytes(), (commit, rel, path)


def authored(scope, name, attempt, commit):
    relative = Path(*name.split('.'))
    source = scope/'source'/relative.with_suffix('.lean')
    receipt = scope/'build'/f'{name}-{attempt:03}.json'
    outcome = read(receipt)
    assert outcome['module'] == name and outcome['exit_code'] == 0
    assert not outcome.get('probe', False) and outcome['watchdog_kill'] is None
    assert 0 < outcome['peak_rss_kb'] <= 8 * 1048576
    elapsed = datetime.fromisoformat(outcome['finished_at']) - datetime.fromisoformat(outcome['started_at'])
    assert elapsed.total_seconds() <= 240
    assert outcome['command'][0] == config['lean'] and '-DmaxHeartbeats=8000000' in outcome['command']
    result = dict(source=record(source), receipt=record(receipt))
    for k, key in [('source_snapshot', 'source_snapshot'), ('log', 'log_path'),
                   ('environment', 'environment'), ('olean', 'olean_path')]:
        path = scope/'environment/environment.json' if key == 'environment' else Path(outcome[key])
        result[k] = record(path)
        assert result[k]['sha256'] == outcome[f'{k}_sha256'], (name, k)
    assert result['source']['sha256'] == outcome['source_sha256'] == outcome['source_sha256_after']
    assert result['source']['sha256'] == result['source_snapshot']['sha256']
    assert Path(result['olean']['path']) == scope/'objects'/relative.with_suffix('.olean')
    for k in ('source', 'receipt', 'source_snapshot'):
        git_check(Path(result[k]['path']), commit)
    result['input_bindings'] = record(scope/'environment/ORIGINAL-BINDINGS.json')
    assert result['input_bindings']['sha256'] == outcome['bindings_sha256']
    result['commit'] = commit
    return result


def verify():
    manifest = read(manifest_file)
    assert sha(config_file) == manifest['environment_sha256']
    assert sha(graph_file) == manifest['import_archive_sha256']
    for item in manifest['ancestry_files'] + manifest['inventory_evidence']:
        assert sha(Path(item['path'])) == item['sha256'], item['path']
    for label, binding in manifest['bindings'].items():
        for kind, item in binding.items():
            if isinstance(item, dict):
                assert sha(Path(item['path'])) == item['sha256'], (label, kind, item['path'])
    routes = json.loads(gzip.decompress(graph_file.read_bytes()))
    assert len(routes) == manifest['module_count']
    search_roots = [Path(p) for p in config['LEAN_PATH'].split(':')]
    assert search_roots == [root/'objects', overlay]
    for name, path in routes.items():
        rel = Path(*name.split('.')).with_suffix('.olean')
        original = Path(path)
        if original.is_relative_to(core):
            assert core/rel == original
            continue
        target = overlay/rel
        assert target.is_symlink() and target.readlink() == original and target.is_file(), name
        assert not (root/'objects'/rel).is_file() and not (core/rel).is_file(), name
    print(f'SOURCE_BINDINGS_PASS records={len(manifest["bindings"])} uniqueModules={len(routes)}', flush=True)


def setup():
    parent = Path(config['bootstrap']['Cylinder']['root'])
    prior = parent/'environment/ORIGINAL-BINDINGS.json'
    earlier_graph = parent/'environment/import-resolution.json.gz'
    inventory = root/'dev/probe/objs/Cylinder-imports.json'
    inventory_receipt = root/'dev/probe/runs/CylinderImports-002.json'
    entries = read(inventory)
    routes = {name: Path(path).resolve(strict=True) for name, path in entries}
    receipt = read(inventory_receipt)
    assert len(routes) == len(entries) and receipt['exit_code'] == 0
    assert receipt['watchdog_kill'] is None and receipt['peak_rss_kb'] > 0
    assert receipt['source_sha256'] == sha(root/'dev/probe/CylinderImports.lean')
    earlier = json.loads(gzip.decompress(earlier_graph.read_bytes()))
    assert all(routes.get(k) == Path(v) for k, v in earlier.items())
    bindings = read(prior)['bindings']
    for name, attempt in [('B2SNativeBornAttachingCircle', 2), ('B2SNativeBornAttachingCircleAudit', 1)]:
        bindings[name] = authored(parent, name, attempt, config['accepted_circle_commit'])
    for name in ('B2SData', 'B2SLocalStatements', 'B2SNativeBirthField'):
        binding = bindings[name]
        for kind in ('source', 'source_snapshot', 'receipt'):
            git_check(Path(binding[kind]['path']), binding['commit'])
    project = Path(config['lean']).parents[3]
    mathlib = project/'stable435/formal/.lake/packages/mathlib'
    for name in ('Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique',
                 'Mathlib.Order.Interval.Set.Infinite'):
        rel = Path(*name.split('.')).with_suffix('.lean')
        commit = '56a005855ea17e0b0958f73ec801ae140b0a1679'
        git_check(mathlib/rel, commit, mathlib, rel)
        bindings[name] = dict(source=record(mathlib/rel), olean=record(routes[name]), commit=commit)
    codex = workspace.parent/'codex/research/git_codex'
    for scope, name, attempt in (
        ('native_relative_critical_swap', 'NativeGradientFlowModel', 5),
        ('native_relative_critical_swap', 'NativeFieldModelTransport', 4),
        ('actual_regular_level_smooth_transport', 'NativeSmoothRegularFlow', 3),
    ):
        receipt = codex/scope/'build'/f'{name}-{attempt:03}.json'
        row = read(receipt)
        assert row['exit_code'] == 0 and row['command'][0] == config['lean']
        source, obj = Path(row['command'][-3]), Path(row['command'][-1])
        assert sha(source) == row['source_sha256'] and obj.resolve() == routes[name]
        bindings[name] = dict(source=record(source), receipt=record(receipt), olean=record(obj))
    name = 'CappedNativeCompleteness'
    review = project/'research/terminal_codex_wave_20261018/proper_flow_review'
    freeze = review/'SOURCE_FREEZE.json'
    bound = read(freeze)['sources'][name]
    source = Path(bound['source'])
    acceptance = review/'root-acceptance.json'
    accepted = read(acceptance)
    verified = review/'verification.json'
    assert accepted['verification_sha256'] == sha(verified)
    assert read(verified)['source_hashes'][name] == sha(source) == bound['sha256']
    assert routes[name] == review/'objects'/f'{name}.olean'
    bindings[name] = dict(source=record(source), receipt=record(verified),
                          acceptance=record(acceptance), freeze=record(freeze),
                          olean=record(routes[name]))
    for name, binding in bindings.items():
        if name in routes:
            assert Path(binding['olean']['path']).resolve() == routes[name], name
    for name, path in routes.items():
        if path.is_relative_to(core):
            continue
        target = overlay/Path(*name.split('.')).with_suffix('.olean')
        target.parent.mkdir(parents=True, exist_ok=True)
        for src, dst in zip(companions(path), companions(target)):
            if src.is_file():
                if not dst.is_symlink():
                    dst.symlink_to(src)
                assert dst.readlink() == src
    graph_file.write_bytes(gzip.compress(json.dumps({n: str(p) for n,p in routes.items()},
                                                   sort_keys=True, separators=(',', ':')).encode(), mtime=0))
    manifest = dict(environment_sha256=sha(config_file), import_archive_sha256=sha(graph_file),
                    module_count=len(routes), ancestry_files=[record(prior), record(earlier_graph)],
                    inventory_evidence=[record(inventory), record(inventory_receipt)], bindings=bindings)
    manifest_file.write_text(json.dumps(manifest, indent=2)+'\n')
    verify()


if __name__ == '__main__':
    if sys.argv[1:] == ['--verify']:
        verify()
    else:
        assert not sys.argv[1:]
        setup()
