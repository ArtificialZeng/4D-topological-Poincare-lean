#!/usr/bin/env python3
"""Only after actual matching main proof succeeds, run the frozen own audit."""
from pathlib import Path
import json,hashlib,subprocess,sys
root=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
prep=json.loads((root/'ROOT_PREP_READY.json').read_text())
assert sha(root/'source/NativeQPositiveLyapunovTarget.lean')==prep['new_target_sha256']
source=root/'source/NativeQPositiveLyapunov.lean'
receipts=sorted((root/'build').glob('NativeQPositiveLyapunov-*.json'));assert receipts, 'Main has not actually compiled'
r=json.loads(receipts[-1].read_text());assert r['exit_code']==0
assert r['source_sha256']==r['source_sha256_after']==sha(source), 'Actual current main receipt required'
assert r['environment_sha256']==sha(root/'environment/environment.json')
template=root/'environment/Audit.lean.txt'
key=str(template.relative_to(root.parents[2]))
assert sha(template)==prep['file_sha256'][key], 'Frozen audit template changed'
audit=root/'source/Audit.lean'
if audit.exists():assert sha(audit)==sha(template), 'Audit must exactly match the frozen strict gate'
else:audit.write_bytes(template.read_bytes())
raise SystemExit(subprocess.run([sys.executable,str(root/'environment/build.py'),'Audit'],cwd=root).returncode)
