"""Save an immutable recovery snapshot of the currently verified auxiliary project.

This is not a standalone dependency distribution or a certificate for the
unproved original four-dimensional endpoint. Existing snapshots are untouched.
"""
from pathlib import Path
import datetime
import hashlib
import json
import re
import shutil
import tarfile

root = Path(__file__).resolve().parents[1]
gate = root / 'research/build435stable'
record = json.loads((gate / 'main-verification.json').read_text())
assert record['verification_passed']
assert record['source_hashes_unchanged_during_verification']
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert all(sha(root / name) == digest for name, digest in record['sources'].items())
dest = root / 'research/checkpoints' / ('stable-' + str(record['module_count']))
assert not dest.exists(), 'An existing immutable snapshot must not be overwritten'
dest.mkdir(parents=True)
for p in sorted(gate.iterdir()):
    if p.is_file() and p.suffix in {'.py', '.json', '.log', '.lean'}:
        shutil.copy2(p, dest / p.name)
archive = dest / 'verified-sources.tar.gz'
with tarfile.open(archive, 'w:gz') as tar:
    for name in sorted(record['sources']):
        tar.add(root / name, arcname=name, recursive=False)
with tarfile.open(archive) as tar:
    for name, digest in record['sources'].items():
        assert hashlib.sha256(tar.extractfile(name).read()).hexdigest() == digest
jobs = re.findall(r'Build completed successfully \((\d+) jobs\)',
                  (gate / 'main-build.log').read_text())
snapshot = {
    'created_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'local_modules': record['module_count'],
    'vendor_modules': record['vendored_reference_module_count'],
    'axiom_queries': record['axiom_check_count'],
    'build_jobs': int(jobs[-1]),
    'source_hashes': len(record['sources']),
    'archive': archive.name,
    'archive_sha256': sha(archive),
    'archive_members_verified': True,
    'scope': 'Verified auxiliary recovery snapshot in the existing workspace; '
             'external dependency checkouts are required. Full original theorem remains incomplete.',
    'original_endpoint_proved': record['full_original_theorem_proved'],
    'submitted': record['submitted'],
}
(dest / 'snapshot.json').write_text(json.dumps(snapshot, indent=2) + '\n')
print(json.dumps(snapshot, indent=2))
