#!/usr/bin/env python3
"""Verify the official objects, source snapshots, and original supplier paths."""
from datetime import datetime
import json
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
from build import config, config_path, digest, root, verify_bindings

modules = (
    'B2SCommonCalibratedRoom',
    'B2SCommonCalibratedAxis',
    'B2SCommonCalibratedRates',
    'B2SCommonCalibratedComparison',
    'B2SCommonCalibratedAudit',
)
integrated_suppliers = {
    '2319addec': (
        'B2SUpperProfileScalar', 'B2SProfileUpperRay', 'B2SProfileUpperPotential',
        'B2SProfileLowerAxis', 'B2SOriginalUpperProfile', 'B2SProfileCalibration',
        'B2SProfileSectionBounds',
    ),
    'ec0709f9f9': (
        'B2SCommonRegularTarget', 'B2SCommonRegularOrbit', 'B2SCommonRegularTube',
        'B2SCommonRegularRead', 'B2SCommonRegularField', 'B2SCommonRegularCutoff',
        'B2SCommonRegularBlend',
    ),
}

def load(path):
    return json.loads(path.read_text())

verify_bindings()
manifest = root / 'environment/ORIGINAL-BINDINGS.json'
search = [Path(p) for p in config['LEAN_PATH'].split(':')]

integration = root.parents[2].parent / 'integration'
bindings = load(manifest)['bindings']
for revision, suppliers in integrated_suppliers.items():
    for module in suppliers:
        [binding] = [b for b in bindings if b['module'] == module]
        source = Path(binding['source'])
        tracked = Path('research/git_codex') / source.parents[1].name / 'source' / source.name
        accepted = subprocess.check_output(['git', '-C', str(integration), 'show', f'{revision}:{tracked}'])
        assert source.read_bytes() == accepted
        receipt = load(Path(binding['receipt']))
        assert receipt['exit_code'] == 0 and receipt['watchdog_kill'] is None and not receipt.get('probe', False)
        duration = receipt.get('elapsed_seconds')
        if duration is None:
            duration = (datetime.fromisoformat(receipt['finished_at'])
                        - datetime.fromisoformat(receipt['started_at'])).total_seconds()
        assert 0 < receipt['peak_rss_kb'] <= 8 * 1024 * 1024 and 0 < duration <= 240
        assert receipt['command'][0] == config['lean']
        assert receipt['command'][1:5] == ['-DautoImplicit=false', '-DmaxHeartbeats=8000000', '-M', '8192']
        assert receipt['source_sha256'] == receipt['source_sha256_after'] == binding['source_sha256']
        assert receipt['command'][-2:] == ['-o', binding['olean']]
        assert receipt['olean_sha256'] == binding['olean_sha256']
        assert digest(Path(receipt['log_path'])) == receipt['log_sha256']
        print(f'{revision} {module} {binding["receipt"]} {binding["source_sha256"]}')


for item in load(manifest)['renamed_upper']:
    original = Path(item['source'])
    local = Path(item['local_source'])
    projected = original.read_text().replace('import B2SOriginalUpperRay', 'import B2SProfileUpperRay').replace(
        'crossing_height_strictAnti', 'upper_crossing_height_strictAnti')
    assert local.read_text() == projected and digest(local) == item['local_source_sha256']
    assert not any((p / (item['module'] + '.olean')).is_file() for p in search)
    print(f"{item['module']} -> {item['local_module']} {item['source_sha256']} {item['local_source_sha256']}")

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
        if (pr['exit_code'] == 0 and pr['source_sha256'] == r['source_sha256']
                and pr['original_bindings_sha256'] == r['original_bindings_sha256']
                and pr['environment_sha256'] == r['environment_sha256']):
            assert pr['probe'] and Path(pr['source_snapshot']).read_bytes() == source.read_bytes()
            assert pr['original_bindings_sha256'] == r['original_bindings_sha256']
            assert pr['environment_sha256'] == r['environment_sha256']
            matches.append(probe.name)
    assert matches
    print(f'{module}: {attempts[-1].name}, {len(attempts)} official, {len(probes)} probes, '
          f'{matches[-1]}, {r["elapsed_seconds"]:.2f} s, {r["peak_rss_kb"]:,} KiB')
    print(f'  source {r["source_sha256"]}\n  object {r["olean_sha256"]}\n  stdout {r["log_sha256"]}')

audit = Path(r['log_path']).read_text()
assert 'COMMON_CALIBRATED_EXACT_TYPES_AND_BINDINGS_PASS' in audit and 'COMMON_CALIBRATED_AUDIT_PASS' in audit
assert (root / 'build/EXACT-TYPES.txt').read_text() == audit
for line in audit.splitlines():
    if 'COMMON_CALIBRATED_' in line:
        print(line)
print('COMMON_CALIBRATED_RECEIPTS_AND_LOCAL_BINDINGS_PASS')
