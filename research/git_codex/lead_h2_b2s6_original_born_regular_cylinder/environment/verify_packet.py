#!/usr/bin/env python3
"""Verify the exact-source development probes and the selected official objects."""
from pathlib import Path
import gzip
import hashlib
import json
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
cfg_path = root/'environment/environment.json'
manifest_path = root/'environment/ORIGINAL-BINDINGS.json'


def read(path):
    return json.loads(path.read_bytes())


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


cfg = read(cfg_path)
version = subprocess.check_output([cfg['lean'], '--version'], text=True).strip()
assert version == cfg['lean_version']
assert sha(Path(cfg['lean'])) == cfg['lean_binary']['sha256']
print(version, flush=True)
print('LEASE_BASE', cfg['base'], flush=True)
subprocess.run([sys.executable, str(root/'environment/pin.py'), '--verify'], check=True)
manifest = read(manifest_path)
archive = root/'environment/bootstrap-imports.json.gz'
assert gzip.decompress(archive.read_bytes()) == (root/'dev/probe/objs/Cylinder-imports.json').read_bytes()
print('BOOTSTRAP_ARCHIVE', sha(archive))
print('IMPORT_ARCHIVE', manifest['import_archive_sha256'])
print('PIN_MANIFEST', sha(manifest_path))
for name in (
    'B2SData', 'B2SLocalStatements', 'B2SNativeBirthHeight', 'B2SNativeBirthField',
    'B2SNativeBornAttachingCircle', 'CappedNativeCompleteness', 'NativeFieldModelTransport',
    'NativeGradientFlowModel', 'NativeSmoothRegularFlow', 'Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique',
):
    binding = manifest['bindings'][name]
    digests = (f'{key}={binding[key]["sha256"]}' for key in ('source','olean','receipt') if key in binding)
    print('SUPPLIER', name, *digests)

criterion = 'DifferentialGeometry.Topology.Manifold.ImmersionCriterionInteriorTarget'
stages = [
    'B2SNativeBornCylinderCore',
    'B2SNativeBornRegularFlow',
    criterion,
    'B2SNativeBornRegularCylinder',
    'B2SNativeBornRegularCylinderEmbedding',
    'B2SNativeBornRegularCylinderAudit',
]
for name in stages:
    relative = Path(*name.split('.'))
    source = root/'source'/relative.with_suffix('.lean')
    code = source.read_text()
    assert not re.search(r'\b(?:sorry|admit|sorryAx)\b', code), name
    assert not re.search(r'^\s*(?:(?:private|protected)\s+)?(?:axiom|unsafe)\b', code, re.M), name
    if name == criterion:
        project = Path(cfg['lean']).parents[3]/'stable435/differential-geometry'
        revision = 'fd2f07fba4c6c102ba626c59153ad98da8f0d442'
        blob = subprocess.check_output(['git', '-C', str(project), 'show',
                                       f'{revision}:{relative.with_suffix(".lean")}'])
        assert source.read_bytes() == blob
        print('VERBATIM_LIBRARY_SOURCE', revision, sha(source))
    builder = root/'environment'/('build_reference.py' if name == criterion else 'build.py')
    for mode, folder in (('final_probe', 'dev/probe/runs'), ('official', 'build')):
        choices = sorted((root/folder).glob(f'{name}-*.json'))
        matches = [p for p in choices if read(p)['exit_code'] == 0
                   and read(p)['source_sha256'] == sha(source)
                   and read(p)['builder_sha256'] == sha(builder)]
        assert matches, (mode, name)
        path = matches[-1]
        row = read(path)
        assert row['watchdog_kill'] is None
        assert 0 < row['elapsed_seconds'] <= 240 and 0 < row['peak_rss_kb'] <= 8 * 1048576
        assert row['command'][0] == cfg['lean'] and '-DmaxHeartbeats=8000000' in row['command']
        assert row['source_sha256'] == row['source_sha256_after'] == row['source_snapshot_sha256']
        assert sha(Path(row['source_snapshot'])) == sha(source)
        assert sha(Path(row['log_path'])) == row['log_sha256']
        assert not re.search(r': (?:error|warning)(?:\b|\()', Path(row['log_path']).read_text())
        assert sha(cfg_path) == row['environment_sha256'] and sha(manifest_path) == row['bindings_sha256']
        print(mode, name, path.name, f'wall_s={row["elapsed_seconds"]:.6f}',
              f'peak_KiB={row["peak_rss_kb"]}', f'source={sha(source)}',
              f'receipt={sha(path)}', f'log={row["log_sha256"]}')
        if mode == 'official':
            output = Path(row['olean_path'])
            directory = root/('objects/imports' if name == criterion else 'objects')
            assert output == directory/relative.with_suffix('.olean')
            assert not output.is_symlink() and sha(output) == row['olean_sha256']
            print('OBJECT', name, row['olean_sha256'])
            if name.endswith('Audit'):
                audit = Path(row['log_path']).read_text()
                assert 'BORN_REGULAR_CYLINDER_CLOSURE_PASS' in audit
                print(next(line for line in audit.splitlines()
                           if 'BORN_REGULAR_CYLINDER_CLOSURE_PASS' in line))
print('PACKET_VERIFICATION_PASS')
