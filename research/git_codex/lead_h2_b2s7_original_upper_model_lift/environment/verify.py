#!/usr/bin/env python3
"""Verify the official objects, source snapshots, and original supplier paths."""
import json
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
from build import config, config_path, digest, root, verify_bindings

modules = (
    'B2SUpperModelLift',
    'B2SOriginalUpperModelLift',
    'B2SOriginalUpperModelSection',
    'B2SOriginalUpperModelGlue',
    'B2SOriginalUpperModelCoordinates',
    'B2SOriginalUpperModelSupplier',
    'B2SOriginalUpperModelRegularValue',
    'B2SOriginalUpperModelAudit',
)

def load(path):
    return json.loads(path.read_text())

verify_bindings()
manifest = root / 'environment/ORIGINAL-BINDINGS.json'
extra = root / 'environment/NATIVE-DEPENDENCIES.json'
search = [Path(p) for p in config['LEAN_PATH'].split(':')]
for item in load(extra):
    path = item['module'].replace('.', '/') + '.olean'
    hits = [p / path for p in search if (p / path).is_file()]
    assert hits == [Path(item['olean'])]
    assert hits[0].resolve() == Path(item['resolved_olean'])
    for key in ('source', 'olean', 'receipt'):
        assert digest(Path(item[key])) == item[key + '_sha256']
    r = load(Path(item['receipt']))
    assert r['exit_code'] == 0 and r['source_sha256'] == item['source_sha256']
    assert r['command'][0] == config['lean'] and item['source'] in r['command']
    assert r['command'][-2:] == ['-o', item['resolved_olean']]
    print(f'{item["module"]} {item["resolved_olean"]} {item["olean_sha256"]}')

port = load(manifest)['euclidean_port']
upstream = Path(port['source'])
local = Path(port['local_source'])
assert digest(upstream) == port['source_sha256'] and digest(local) == port['local_source_sha256']
body = b''.join(upstream.read_bytes().splitlines(keepends=True)[port['first_line']-1:port['last_line']])
assert body in local.read_bytes()

version = subprocess.check_output([config['lean'], '--version'], text=True).strip()
assert '4.35.0' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
print(version)
print('environment', digest(config_path))
print('original bindings', digest(manifest))
print('native dependencies', digest(extra))
for module in modules:
    attempts = sorted((root / 'build').glob(f'{module}-*.json'))
    assert 1 <= len(attempts) <= 3
    r = load(attempts[-1])
    source = root / 'source' / f'{module}.lean'
    assert r['exit_code'] == 0 and r['watchdog_kill'] is None and not r['probe']
    assert r['source_sha256'] == r['source_sha256_after'] == digest(source)
    assert digest(Path(r['source_snapshot'])) == r['source_sha256']
    assert digest(Path(r['log_path'])) == r['log_sha256']
    assert r['build_script_sha256'] == digest(root / 'environment/build.py')
    assert r['environment_sha256'] == digest(config_path)
    assert r['original_bindings_sha256'] == digest(manifest)
    assert 0 < r['peak_rss_kb'] <= 8 * 1024 * 1024 and r['elapsed_seconds'] <= 240
    assert r['command'][1:5] == ['-DautoImplicit=false', '-DmaxHeartbeats=8000000', '-M', '8192']
    obj = root / 'objects' / f'{module}.olean'
    assert [p / obj.name for p in search if (p / obj.name).is_file()] == [obj]
    assert digest(obj) == r['olean_sha256'] and Path(r['olean_path']) == obj
    probes = sorted((root / 'dev/runs').glob(f'{module}-*.json'))
    matches = []
    for probe in probes:
        pr = load(probe)
        if pr['exit_code'] == 0 and pr['source_sha256'] == r['source_sha256']:
            assert pr['probe'] and Path(pr['source_snapshot']).read_bytes() == source.read_bytes()
            assert pr['original_bindings_sha256'] == r['original_bindings_sha256']
            assert pr['environment_sha256'] == r['environment_sha256']
            matches.append(probe.name)
    assert matches
    print(f'{module}: {attempts[-1].name}, {len(attempts)} official, {len(probes)} probes, '
          f'{matches[-1]}, {r["elapsed_seconds"]:.2f} s, {r["peak_rss_kb"]:,} KiB')
    print(f'  source {r["source_sha256"]}\n  object {r["olean_sha256"]}\n  stdout {r["log_sha256"]}')

audit = Path(r['log_path']).read_text()
assert 'UPPER_EXACT_TYPES_AND_BINDINGS_PASS' in audit and 'UPPER_AUDIT_PASS' in audit
assert (root / 'build/EXACT-TYPES.txt').read_text() == audit
for line in audit.splitlines():
    if 'UPPER_' in line:
        print(line)
print('UPPER_RECEIPTS_AND_LOCAL_BINDINGS_PASS')
