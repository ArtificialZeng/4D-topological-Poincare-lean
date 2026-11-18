#!/usr/bin/env python3
"""Verify the final build against the current proof source, objects, and audit."""
import hashlib
import json
from datetime import datetime
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
config = root / 'environment/environment.json'
hash_of = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
settings = json.loads(config.read_text())
manifest = root / 'environment/supplier-bindings.json'
live_manifest = subprocess.check_output([sys.executable, str(root / 'environment/pin.py')])
assert manifest.read_bytes() == live_manifest, manifest
version = subprocess.check_output([settings['lean'], '--version'], text=True).strip()
assert 'version 4.35.0' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
print(version)
bound = json.loads(live_manifest)
print(f"Suppliers: {len(bound['direct'])} direct, {len(bound['shared_original'])} shared, "
      f"{len(bound['flow_imports'])} flow imports, {hash_of(manifest)}")
modules = [
    'B2SWholeLyapunovTarget', 'B2SWholeLyapunovRooms', 'B2SWholeLyapunovMiddle',
    'B2SWholeLyapunovGlue', 'B2SWholeLyapunov', 'B2SWholeLyapunovAudit',
]
for module in modules:
    source = root / 'source' / (module + '.lean')
    receipt = max((root / 'build').glob(module + '-*.json'))
    r = json.loads(receipt.read_text())
    assert r['module'] == module and r['exit_code'] == 0 and r['watchdog_kill'] is None, receipt
    assert 0 < r['peak_rss_kb'] <= 8 * 1024 * 1024, receipt
    elapsed = (datetime.fromisoformat(r['finished_at']) - datetime.fromisoformat(r['started_at'])).total_seconds()
    assert elapsed <= 240 and '-DmaxHeartbeats=8000000' in r['command'], receipt
    assert r['command'][r['command'].index('-M') + 1] == '8192', receipt
    assert r['source_sha256'] == r['source_sha256_after'] == hash_of(source), source
    assert r['source_snapshot_sha256'] == hash_of(Path(r['source_snapshot'])) == hash_of(source), receipt
    assert r['environment_sha256'] == hash_of(config), config
    assert r['olean_sha256'] == hash_of(root / 'objects' / (module + '.olean')), receipt
    log = Path(r['log_path'])
    assert r['log_sha256'] == hash_of(log), log
    output = log.read_text()
    assert 'error:' not in output and 'warning:' not in output, log
    if module == 'B2SWholeLyapunovAudit':
        mark = next(line for line in output.splitlines() if 'B2S_WHOLE_LYAPUNOV_AUDIT_PASS' in line)
        print(mark.rsplit('B2S_WHOLE_LYAPUNOV_AUDIT_PASS', 1)[1].strip())
    print(f'{receipt.stem}: {elapsed:.2f} s, {r["peak_rss_kb"]:,} KiB, {r["source_sha256"]}')
