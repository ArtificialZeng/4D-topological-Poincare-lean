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


def flat_binding(entry):
    return {k: {'path': entry[k], 'sha256': entry[f'{k}_sha256']}
            for k in ('source', 'olean', 'receipt', 'source_snapshot', 'log', 'whole_source_verification')
            if f'{k}_sha256' in entry}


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
        result[k] = record(Path(outcome[key]))
        assert result[k]['sha256'] == outcome[f'{k}_sha256'], (name, k)
    assert result['source']['sha256'] == outcome['source_sha256'] == outcome['source_sha256_after']
    assert result['source']['sha256'] == result['source_snapshot']['sha256']
    assert Path(result['olean']['path']) == scope/'objects'/relative.with_suffix('.olean')
    for k in ('source', 'receipt', 'source_snapshot'):
        git_check(Path(result[k]['path']), commit)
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
    for pairs in manifest['coalesced'].values():
        for item in pairs.values():
            assert sha(Path(item['path'])) == item['sha256'], item['path']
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
    for name in manifest['excluded_modules']:
        assert name not in routes and all(not (p/f'{name}.olean').exists() for p in search_roots)
    print(f'SOURCE_BINDINGS_PASS records={len(manifest["bindings"])} uniqueModules={len(routes)}', flush=True)


def setup():
    inputs = config['bootstrap']
    disk, flow, birth = (Path(inputs[k]['root']) for k in ('Disk', 'Flow', 'Trading'))
    disk_manifest = disk/'environment/ORIGINAL-BINDINGS.json'
    flow_environment = flow/'environment/environment.json'
    birth_manifest = birth/'environment/ORIGINAL-BINDINGS.json'
    disk_provenance, flow_provenance, birth_provenance = (read(p) for p in
                                                       (disk_manifest, flow_environment, birth_manifest))
    routes = {}
    sources = {}
    counts = {}
    coalesced = {}
    inventory_evidence = []
    for lane in ('Flow', 'Disk', 'Trading'):
        inventory = root/'dev/probe/objs'/f'{lane}-imports.json'
        inventory_receipt = root/'dev/probe/runs'/f'{lane}Imports-001.json'
        result = read(inventory_receipt)
        assert result['exit_code'] == 0 and result['lean_path'] == inputs[lane]['LEAN_PATH']
        inventory_evidence += [record(inventory_receipt), record(inventory)]
        entries = read(inventory)
        assert len(entries) == len(dict(entries))
        counts[lane] = len(entries)
        for name, path in entries:
            path = Path(path).resolve(strict=True)
            existing = routes.setdefault(name, path)
            sources.setdefault(name, []).append(lane)
            if existing != path:
                for a, b in zip(companions(existing), companions(path)):
                    assert a.is_file() == b.is_file(), (name, a, b)
                    if a.is_file():
                        assert sha(a) == sha(b), (name, a, b)
                coalesced[name] = {'provider': record(existing), 'byte_equal_alternate': record(path)}
    assert set(coalesced) == {'ComplementaryPlaneExtension', 'ComplementaryPlaneTarget'}
    frozen_entry = next(b for b in disk_provenance['bindings'] if b['module'] == 'B2SLocalStatements')
    frozen_scope = Path(frozen_entry['source']).parents[1]
    assert sources['B2SLocalStatements'] == ['Flow', 'Disk', 'Trading']
    assert routes['B2SLocalStatements'] == Path(frozen_entry['resolved_olean'])
    excluded = ['B2SManifoldCircleTube', 'B2SManifoldRank', 'B2SManifoldRankConsumer', 'B2SManifoldRankAudit']
    assert not (set(excluded) & routes.keys())
    assert routes['B2SManifoldRankTarget'].parent.parent.name == 'lead_h2_manifold_boundary_rank'
    bindings = {}

    def bind(name, entry, group, external=False):
        if name in routes and 'olean' in entry and not external:
            assert sha(routes[name]) == entry['olean']['sha256'], (group, name)
        for kind, file in entry.items():
            if isinstance(file, dict):
                assert sha(Path(file['path'])) == file['sha256'], (group, name, kind)
        bindings[f'{group}:{name}'] = entry

    for e in disk_provenance['bindings'] + disk_provenance['shared_bindings']:
        binding = flat_binding(e)
        if e.get('integration_sha'):
            git_check(Path(e['source']), e['integration_sha'])
        if 'receipt' in binding:
            receipt = read(Path(e['receipt']))
            assert receipt.get('source_sha256', e['source_sha256']) == e['source_sha256']
            assert receipt.get('olean_sha256', e['olean_sha256']) == e['olean_sha256']
            for key in ('source_snapshot', 'log_path'):
                if key in receipt:
                    label = 'log' if key == 'log_path' else key
                    binding[label] = record(Path(receipt[key]))
                    assert binding[label]['sha256'] == receipt[f'{label}_sha256']
        bind(e['module'], binding, 'disk input')
    for e in [disk_provenance['original_interior_audit']] + [
        m['original'] for m in disk_provenance['interior_rebinding']
    ]:
        bind(e['module'], flat_binding(e), 'original interior evidence', external=True)
    disk_commit = config['disk_author_commit']
    renames = {m['original']['module']: m['new_module'] for m in disk_provenance['interior_rebinding']}
    for m in disk_provenance['interior_rebinding']:
        name = m['new_module']
        original = Path(m['original']['source']).read_bytes()
        lines = original.splitlines(keepends=True)
        for i, line in enumerate(lines):
            if line.startswith(b'import '):
                old = line.split()[1].decode()
                if old in renames:
                    assert m['import_changes'][old] == renames[old]
                    lines[i] = line.replace(old.encode(), renames[old].encode(), 1)
        assert b''.join(lines) == Path(m['new_source']).read_bytes()
        result = authored(disk, name, 1, disk_commit)
        assert result['source']['sha256'] == m['new_source_sha256']
        assert routes[name] == Path(result['olean']['path'])
        bind(name, result, 'disk')
    for name in ('B2S5OriginalDisk', 'B2S5OriginalDiskAudit'):
        bind(name, authored(disk, name, 1, disk_commit), 'disk')

    for name, e in flow_provenance['supplier_bindings'].items():
        file = Path(e['receipt'])
        binding = {k: v for k, v in e.items() if isinstance(v, dict)}
        binding['receipt'] = dict(path=str(file), sha256=e['receipt_sha256'])
        bind(name, binding, 'flow input')
    for name, e in flow_provenance['canonical_libraries'].items():
        bind(name, {k: e[k] for k in ('source', 'olean')}, 'flow library')
    for name, e in flow_provenance['legacy_flow_receipts'].items():
        bind(name, {k: v for k, v in e.items() if isinstance(v, dict)}, 'earlier flow evidence')
    flow_commit = config['accepted_flow_commit']
    for name, wrapper in flow_provenance['vendor_wrappers'].items():
        result = authored(flow, name, 1, flow_commit)
        assert sha(Path(wrapper['path'])) == wrapper['sha256'] == result['source']['sha256']
        git_check(Path(wrapper['path']), flow_provenance['differential_geometry_commit'],
                  Path(flow_provenance['differential_geometry_checkout']), wrapper['git_path'])
        assert routes[name] == Path(result['olean']['path'])
        bind(name, result, 'flow')
    for name in ('B2SAmbientFlowExtension', 'B2SAmbientFlowExtensionAudit'):
        bind(name, authored(flow, name, 1, flow_commit), 'flow')

    frozen_commit = config['accepted_source_commit']
    for name, attempt in [('B2SData', 3), ('B2SLocalStatements', 2), ('B2SStatements', 1)]:
        bind(name, authored(frozen_scope, name, attempt, frozen_commit), 'frozen')
    for e in birth_provenance['bindings']:
        name = e['module']
        attempt = int(Path(e['receipt']).stem.rsplit('-', 1)[1])
        binding = authored(frozen_scope, name, attempt, frozen_commit)
        for key in ('receipt', 'source', 'olean'):
            assert binding[key]['sha256'] == e[f'{key}_sha256'], (name, key)
        bind(name, binding, 'birth input')
    for name, attempt in [('B2SLiteralCutoffs', 2), ('B2SLiteralProduct', 1), ('B2SLiteralHeight', 1),
                          ('B2SLiteralOrbit', 2), ('B2SLiteralLocalBirth', 2), ('B2SLiteralAudit', 2)]:
        bind(name, authored(birth, name, attempt, config['accepted_birth_commit']), 'birth')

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
                    module_count=len(routes), inventory_counts=counts,
                    coalesced=coalesced, excluded_modules=excluded,
                    ancestry_files=[record(p) for p in (disk_manifest, flow_environment, birth_manifest)],
                    inventory_evidence=inventory_evidence, bindings=bindings)
    manifest_file.write_text(json.dumps(manifest, indent=2)+'\n')
    verify()


if __name__ == '__main__':
    if sys.argv[1:] == ['--verify']:
        verify()
    else:
        assert not sys.argv[1:]
        setup()
