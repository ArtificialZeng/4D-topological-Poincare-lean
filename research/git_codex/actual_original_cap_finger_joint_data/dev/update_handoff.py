from pathlib import Path
import hashlib,json
r=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
receipts=[(p,json.loads(p.read_text())) for p in sorted((r/'build').glob('*.json'))]
fail={}
for p,j in receipts:
 fail.setdefault(j['module'],0)
 fail[j['module']]+=j['exit_code']!=0
notes=(r/'dev/status.txt').read_text() if (r/'dev/status.txt').exists() else 'Import probe passed; supplier search finished. Whole joint target drafted; no joint existence claimed.'
state=(r/'dev/task_status.txt').read_text().strip() if (r/'dev/task_status.txt').exists() else 'PARTIAL'
lines=['# HANDOFF — LEAD-CX-CAPINIT follow-up 1','', 'Status: '+state+'.','',notes,'','The original theorem is INCOMPLETE. Each round removes one mixed lens–cap pair and adds cap double points. Joint existence and the requested iteration theorem are conditional on the two frozen named R1/R2 residuals; R3 is supplied by the SAME D construction.','','## Official receipts and failed-build counts','']
for p,j in receipts: lines.append(f"- {p.relative_to(r)}: exit {j['exit_code']}; peak {j['peak_rss_kb']} KiB; source {j['source_sha256']}")
for mod,n in sorted(fail.items()):lines.append(f'- {mod}: {n} failed official builds.')
if not receipts:lines.append('- None yet.')
lines+=['','## Probe attempts','']
for p in sorted((r/'dev/probe/runs').glob('*/log.txt')):
 last=p.read_text().splitlines()[-1:]
 lines.append(f'- {p.parent.relative_to(r)}: '+(' '.join(last) if last else 'running'))
lines+=['','## Files and hashes','','`FILES.sha256` lists every current scope file (including this handoff) except the manifest itself. Pre-existing environment/runner/import-probe files are included for preservation binding. Objects and all failed-attempt snapshots/logs are retained.','','## Review points','','1. R1 still needs an actual original residual label; existing family conclusions quantify over k and do not supply Nonempty J.','2. R2 must hold on the SAME selected corrected d; the existing full five-field theorem is on a different relative replacement β, and GP-a/GP-b are 1D/2D.','3. R3 is retained from the SAME D producer/Δ; check the enhanced proof attribution and same-D C selection.']
(r/'HANDOFF.md').write_text('\n'.join(lines)+'\n')
files=sorted(p for p in r.rglob('*') if p.is_file() and p.name!='FILES.sha256')
(r/'FILES.sha256').write_text(''.join(sha(p)+'  '+str(p.relative_to(r))+'\n' for p in files))
