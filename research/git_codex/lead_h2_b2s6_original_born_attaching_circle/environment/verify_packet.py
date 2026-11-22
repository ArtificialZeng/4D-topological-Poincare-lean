#!/usr/bin/env python3
"""Verify the selected source, exact-source probes and official output receipts."""
from pathlib import Path
import gzip
import hashlib
import json
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
config_file = root/'environment/environment.json'


def read(path):
    return json.loads(path.read_bytes())


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


config = read(config_file)
version = subprocess.check_output([config['lean'], '--version'], text=True).strip()
assert version == config['lean_version']
assert sha(Path(config['lean'])) == config['lean_binary']['sha256']
print(version, flush=True)
print('LEASE_BASE', config['base'], flush=True)
subprocess.run([sys.executable, str(root/'environment/pin.py'), '--verify'], check=True)
manifest = read(root/'environment/ORIGINAL-BINDINGS.json')
archive = root/'environment/bootstrap-imports.json.gz'
assert gzip.decompress(archive.read_bytes()) == (root/'dev/probe/objs/Circle-imports.json').read_bytes()
print('BOOTSTRAP_ARCHIVE', sha(archive))
print('IMPORT_ARCHIVE', manifest['import_archive_sha256'])
print('PIN_MANIFEST', sha(root/'environment/ORIGINAL-BINDINGS.json'))
for name in (
    'B2SData', 'B2SLocalStatements', 'B2SNativeBirthHeight', 'B2SNativeBirthField',
    'B2SNativeBirthState', 'B2SNativeBirthStateAudit',
    'DifferentialGeometry.Topology.Morse.Strip.StripFlow',
    'DifferentialGeometry.Topology.Morse.Rearrangement.Transversality',
    'DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField',
    'Mathlib.Geometry.Manifold.Instances.Sphere',
):
    binding = manifest['bindings'][name]
    digests = (f'{key}={binding[key]["sha256"]}' for key in ('source', 'olean', 'receipt')
               if key in binding)
    print('SUPPLIER', name, *digests)

stages = [
    ('B2SNativeBornAttachingCircle', 14, 2),
    ('B2SNativeBornAttachingCircleAudit', 2, 1),
]
for name, probe_num, official_num in stages:
    source = root/'source'/f'{name}.lean'
    code = source.read_text()
    assert not re.search(r'\b(?:sorry|admit|sorryAx)\b', code), name
    assert not re.search(r'^\s*(?:(?:private|protected)\s+)?(?:axiom|unsafe)\b', code, re.M), name
    for mode, path in (
        ('final_probe', root/'dev/probe/runs'/f'{name}-{probe_num:03}.json'),
        ('official', root/'build'/f'{name}-{official_num:03}.json'),
    ):
        row = read(path)
        assert row['exit_code'] == 0 and row['watchdog_kill'] is None, path
        assert 0 < row['elapsed_seconds'] <= 240 and 0 < row['peak_rss_kb'] <= 8 * 1048576, path
        assert row['command'][0] == config['lean'] and '-DmaxHeartbeats=8000000' in row['command'], path
        assert row['source_sha256'] == row['source_sha256_after'] == row['source_snapshot_sha256'] == sha(source)
        assert sha(Path(row['source_snapshot'])) == sha(source)
        assert sha(Path(row['log_path'])) == row['log_sha256']
        assert not re.search(r': (?:error|warning)(?:\b|\()', Path(row['log_path']).read_text()), path
        assert sha(config_file) == row['environment_sha256']
        assert sha(root/'environment/ORIGINAL-BINDINGS.json') == row['bindings_sha256']
        assert sha(root/'environment/build.py') == row['builder_sha256']
        print(mode, name, path.name, f'wall_s={row["elapsed_seconds"]:.6f}',
              f'peak_KiB={row["peak_rss_kb"]}', f'source={sha(source)}',
              f'receipt={sha(path)}', f'log={row["log_sha256"]}')
        if mode == 'official':
            assert sha(Path(row['olean_path'])) == row['olean_sha256']
            print('OBJECT', name, row['olean_sha256'])
assert 'BORN_ATTACHING_CIRCLE_CLOSURE_PASS owned=45 constants=38764 axioms=[Quot.sound, Classical.choice, propext]' in (
    root/'build/B2SNativeBornAttachingCircleAudit-001.log').read_text()
print('PACKET_VERIFICATION_PASS')
