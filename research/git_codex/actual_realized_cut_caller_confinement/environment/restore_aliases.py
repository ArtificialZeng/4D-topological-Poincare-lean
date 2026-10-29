#!/usr/bin/env python3
"""Historical compatibility entry point: final implementation needs NO alias."""
from pathlib import Path
import json,hashlib
scope=Path(__file__).resolve().parents[1]
assert json.loads((scope/'environment/compatibility_aliases.json').read_text())=={}
e=json.loads((scope/'environment/reused_completion_chart_module.json').read_text())
H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert H(e['source'])==e['source_sha256']==H(e['old_source'])
assert H(e['object'])==e['object_sha256']
assert H(e['receipt'])==e['receipt_sha256']
print('NO ACTIVE ALIAS; exact existing CapPairingCompletionCharts verified')
