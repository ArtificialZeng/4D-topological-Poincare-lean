"""Normalize derived dependency provenance from the actual independent runs.

No proof, input hash manifest, run, or verification result is changed.
The initial dependency descriptors retained author command labels; these are
kept explicitly as baseline metadata, and command/log fields are replaced by
the actual independently executed commands already recorded in runs.json.
"""
from pathlib import Path
import json

w = Path(__file__).resolve().parent
ev = w / 'evidence'
v = json.loads((ev / 'verification.json').read_text())
assert v['pass']
runs = {r['stage']: r for r in v['runs']}
fresh = json.loads((ev / 'fresh-library-provenance.json').read_text())
for n, row in fresh.items():
    r = runs[n]
    assert r['exit_code'] == 0 and r['diagnostic_bytes'] == 0
    row.setdefault('author_baseline_command', row['command'])
    row['command'] = r['command']
    row['log'] = r['log']
    row['independent_run'] = r
(ev / 'fresh-library-provenance.json').write_text(json.dumps(fresh, indent=2) + '\n')
p = ev / 'source-object-provenance.json'
d = json.loads(p.read_text())
d['fresh_missing_library_sources'] = fresh
d['provenance_note'] = 'Actual independent run commands normalized after the gate; author baseline commands retained separately. Run records and verified inputs are unchanged.'
p.write_text(json.dumps(d, indent=2) + '\n')
