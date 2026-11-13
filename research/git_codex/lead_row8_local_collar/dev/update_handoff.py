"""Scope-local evidence index; no environment or external writes."""
import hashlib
import json
from pathlib import Path
import sys

root = Path(__file__).resolve().parent.parent
receipts = sorted((root / 'build').glob('*.json'))
rows = []
counts = {}
for p in receipts:
    j = json.loads(p.read_text())
    counts.setdefault(j['module'], 0)
    rows.append(f"| build/{p.name} | {j['exit_code']} | {j['source_sha256']} |")
    if j['exit_code'] != 0:
        counts[j['module']] = counts.get(j['module'], 0) + 1
probe_failures = []
probe_counts = {}
probe_modules = {'Imp': 'prepared import', 'Target': 'LocalCollarTarget',
                 'Model': 'StandardRootChart', 'Room': 'RootChartRoom',
                 'Collar': 'LocalAdmissibleCollar', 'Audit': 'AuditLocalCollar'}
for p in sorted((root / 'dev/probe/runs').glob('*/log.txt')):
    lines = p.read_text().splitlines()
    trailer = next((s for s in reversed(lines) if s.startswith('exit=')), '')
    module = probe_modules.get(p.parent.name.split('-', 1)[1], p.parent.name)
    probe_counts.setdefault(module, 0)
    if trailer and not trailer.startswith('exit=0 '):
        probe_counts[module] += 1
        probe_failures.append(f'- {p.parent.name}: {trailer}')
status, item = sys.argv[1:3]
text = f'''# LEAD-CX-ROW8-COLLAR handoff

Status: {status}. Latest finished item: {item}.
Claude leads. No external writes, Git state changes, network, subagents,
environment edits or direct Lean invocations. Only the supplied runners used.

Conditional scope: the theorem takes the SAME supplied SourcePlacement and a
supplied root-chart configuration. The identity standard-model chart witnesses
only the local coordinate structure. Source/chart existence in the full
controlled construction, rows 5–7, raw comparisons, frame provenance, row-10
normalization and poincare_4d_topological remain OPEN/INCOMPLETE.

## Official receipts

| Receipt | Exit | Source SHA256 |
|---|---:|---|
''' + '\n'.join(rows) + f'''

Failed official builds per module: {json.dumps(counts, sort_keys=True)}.
Failed probes per module: {json.dumps(probe_counts, sort_keys=True)}.
Failed probes (archived; per-module budget at most 15):
''' + ('\n'.join(probe_failures) or '- None.') + '''

All created files, including probe snapshots, receipts, objects and this handoff,
have SHA256 in SHA256SUMS. The manifest itself is the sole self-hash exception.
Prepared environment files, Imp.lean and run001 were supplied by the lead.
See PLAN.md, TARGET_FREEZE.sha256 and REPORT.md (when present) for exact scope.
'''
(root / 'HANDOFF.md').write_text(text)
excluded = {'SHA256SUMS', 'dev/probe/Imp.lean'}
files = sorted(p for p in root.rglob('*') if p.is_file()
               and p.relative_to(root).as_posix() not in excluded
               and not p.relative_to(root).as_posix().startswith(('environment/', 'dev/probe/runs/001-Imp/')))
(root / 'SHA256SUMS').write_text(''.join(
    hashlib.sha256(p.read_bytes()).hexdigest() + '  ' + p.relative_to(root).as_posix() + '\n'
    for p in files))
print(f'{status}: {item}; receipts={len(receipts)}, failed_official={counts}, failed_probes={len(probe_failures)}, hashed_files={len(files)}')
