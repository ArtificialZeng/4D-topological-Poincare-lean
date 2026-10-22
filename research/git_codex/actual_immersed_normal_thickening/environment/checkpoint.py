#!/usr/bin/env python3
"""Seal a successfully compiled all-owned kernel/std3/safety checkpoint."""
import datetime, hashlib, json, pathlib, re, sys
root = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
name, gate = sys.argv[1:]
out = root / (name + '.json')
assert not out.exists(), out
gr = sorted((root / 'build').glob(gate + '-*.json'))[-1]
g = json.loads(gr.read_text())
assert g['exit_code'] == 0
log = pathlib.Path(g['log_path']).read_text()
modules = re.findall(r'^MODULE\t([^\t]+)\t\d+$', log, re.M)
count = int(re.search(r'^COUNT\t(\d+)$', log, re.M)[1])
assert len(re.findall(r'^AUDIT\t', log, re.M)) == count
gates = ['AuditPointwiseNormalJet', 'AuditChartMotion', 'AuditJointNormalFamily', 'AuditAtlasAndWeightedJet', 'AuditRawZeroJet', 'AuditActualImmersedThickening', 'AuditOriginalImmersedThickening']
modules += gates[:gates.index(gate)+1]
records = {}
for module in modules:
    file = sorted((root / 'build').glob(module + '-*.json'))[-1]
    r = json.loads(file.read_text())
    assert r['exit_code'] == 0 and r['watchdog_reason'] is None
    assert r['source_sha256'] == sha(root / 'source' / (module + '.lean'))
    assert r['olean_sha256'] == sha(pathlib.Path(r['olean_path']))
    records[module] = dict(receipt=str(file), receipt_sha256=sha(file),
        source_sha256=r['source_sha256'], olean_sha256=r['olean_sha256'])
out.write_text(json.dumps(dict(at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    status='ACTUAL_COMPILED_STD3_SAFETY_PASS', audited_declarations=count,
    gate=gate, records=records), indent=2)+'\n')
print(name + ' ALL' + str(count))
