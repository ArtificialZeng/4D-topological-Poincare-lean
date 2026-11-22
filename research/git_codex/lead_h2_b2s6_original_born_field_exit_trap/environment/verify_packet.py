#!/usr/bin/env python3
"""Verify source provenance, official artifacts, and the final elaboration audit."""
from datetime import datetime
from pathlib import Path
import gzip
import hashlib
import json
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
config_file = root / 'environment/environment.json'
manifest_file = root / 'environment/ORIGINAL-BINDINGS.json'
builder = root / 'environment/build.py'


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
subprocess.run([sys.executable, str(root / 'environment/pin.py'), '--verify'], check=True)
manifest = read(manifest_file)
bootstrap = root / 'environment/bootstrap-imports.json.gz'
inventory = root / 'dev/probe/objs/Trap-imports.json'
assert gzip.decompress(bootstrap.read_bytes()) == inventory.read_bytes()
print('BOOTSTRAP_ARCHIVE', sha(bootstrap))
print('IMPORT_ARCHIVE', manifest['import_archive_sha256'])
print('PIN_MANIFEST', sha(manifest_file))

for name in (
    'B2SData', 'B2SLocalStatements', 'B2SNativeBirthHeight', 'B2SNativeBirthField',
    'B2SNativeBornAttachingCircle', 'B2SNativeBornCylinderCore',
    'B2SNativeBornRegularFlow', 'B2SNativeBornRegularCylinder',
    'B2SNativeBornRegularCylinderEmbedding', 'B2SNativeBornRegularCylinderAudit',
    'CappedNativeCompleteness', 'NativeGradientFlowModel', 'NativeSmoothRegularFlow',
    'Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique',
):
    binding = manifest['bindings'][name]
    digests = (f'{key}={binding[key]["sha256"]}' for key in ('source', 'olean', 'receipt') if key in binding)
    print('SUPPLIER', name, binding.get('commit', ''), *digests)
reference = next(Path(row['path']) for row in manifest['ancestry_files']
                 if row['path'].endswith('/PartnerBirth.lean'))
revision = 'fd2f07fba4c6c102ba626c59153ad98da8f0d442'
project = reference.parents[5]
original = subprocess.check_output(['git', '-C', str(project), 'show',
                                    f'{revision}:{reference.relative_to(project)}'])
assert original == reference.read_bytes()
print('REFERENCE', revision, sha(reference), reference)

stages = [
    'B2SBornExitCoordinates', 'B2SBornCoreExit', 'B2SBornFaceRead',
    'B2SBornOldChamber', 'B2SBornOldExit', 'B2SBornOldOutlet', 'B2SBornExitTrapAudit',
]
verified = {}
for name in stages:
    source = root / 'source' / f'{name}.lean'
    code = source.read_text()
    assert not re.search(r'\b(?:sorry|admit|sorryAx)\b', code), name
    assert not re.search(r'^\s*(?:(?:private|protected)\s+)?(?:axiom|unsafe)\b', code, re.M), name
    final_probe = None
    for mode, folder in (('final_probe', 'dev/probe/runs'), ('official', 'build')):
        receipts = sorted((root / folder).glob(f'{name}-*.json'))
        if mode == 'official':
            assert 0 < len(receipts) <= config['max_official_attempts_per_module']
            for attempt in receipts:
                attempt_row = read(attempt)
                assert sha(Path(attempt_row['source_snapshot'])) == attempt_row['source_snapshot_sha256']
                assert sha(Path(attempt_row['log_path'])) == attempt_row['log_sha256']
        matches = [path for path in receipts if read(path)['exit_code'] == 0
                   and read(path)['source_sha256'] == sha(source)
                   and read(path)['builder_sha256'] == sha(builder)]
        assert matches, (mode, name)
        path = matches[-1]
        row = read(path)
        assert row['watchdog_kill'] is None
        assert 0 < row['elapsed_seconds'] <= 240 and 0 < row['peak_rss_kb'] <= 8 * 1048576
        assert row['command'][0] == config['lean'] and '-DmaxHeartbeats=8000000' in row['command']
        assert row['command'][row['command'].index('-M') + 1] == '8192'
        assert row['cwd'] == str(root) and row['lean_path'] == config['LEAN_PATH']
        assert row['source_sha256'] == row['source_sha256_after'] == row['source_snapshot_sha256']
        assert sha(Path(row['source_snapshot'])) == sha(source)
        assert sha(Path(row['log_path'])) == row['log_sha256']
        assert not re.search(r': (?:error|warning)(?:\b|\()', Path(row['log_path']).read_text())
        assert sha(config_file) == row['environment_sha256'] and sha(manifest_file) == row['bindings_sha256']
        print(mode, name, path.name, f'wall_s={row["elapsed_seconds"]:.6f}',
              f'peak_KiB={row["peak_rss_kb"]}', f'source={sha(source)}',
              f'receipt={sha(path)}', f'log={row["log_sha256"]}')
        if mode == 'final_probe':
            final_probe = row
            assert '-o' not in row['command']
            continue
        assert final_probe is not None
        assert datetime.fromisoformat(final_probe['finished_at']) <= datetime.fromisoformat(row['started_at'])
        output = Path(row['olean_path'])
        assert output == root / 'objects' / f'{name}.olean'
        assert not output.is_symlink() and sha(output) == row['olean_sha256']
        assert row['command'][row['command'].index('-o') + 1] == str(output)
        print('OBJECT', name, row['olean_sha256'])
        for imported in re.findall(r'^import\s+([\w.]+)\s*$', code, re.M):
            if imported in stages:
                dependency = verified[imported]
                assert datetime.fromisoformat(dependency['finished_at']) <= datetime.fromisoformat(final_probe['started_at'])
                print('OWNED_IMPORT', name, imported, dependency['olean_sha256'])
        verified[name] = row
        if name.endswith('Audit'):
            audit = Path(row['log_path']).read_text()
            assert 'ORIGINAL_OWNERS_PASS' in audit
            assert audit.count('DIRECT_USE_PASS') == 8
            result = next(line for line in audit.splitlines() if 'BORN_EXIT_TRAP_CLOSURE_PASS' in line)
            print(result)

print('PACKET_VERIFICATION_PASS')
