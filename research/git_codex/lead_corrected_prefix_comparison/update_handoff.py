from pathlib import Path
import hashlib,json,sys
r=Path(__file__).resolve().parent
status=sys.argv[1] if len(sys.argv)>1 else 'PARTIAL'
note=sys.argv[2] if len(sys.argv)>2 else 'In progress.'
receipts=[]
for p in sorted((r/'build').glob('*.json')):
 d=json.loads(p.read_text()); receipts.append((p,d))
failed={}
probes={}
for p,d in receipts:
 if d['exit_code']!=0: failed[d['module']]=failed.get(d['module'],0)+1
for p in sorted((r/'dev/probe/runs').glob('*/log.txt')):
 s=p.read_text(); n=p.parent.name.split('-',1)[1]
 if 'exit=0 ' not in s: probes[n]=probes.get(n,0)+1
lines=[f'# LEAD-CX-ROW1-PREFIX handoff\n\nStatus {status}. {note}\n\nOriginal poincare_4d_topological INCOMPLETE. All writes confined to this scope. No Git mutations, network, subagents, environment or configuration changes.\n', '## Official receipts\n']
for p,d in receipts: lines.append(f'- {p.relative_to(r)}: exit {d["exit_code"]}, source SHA256 {d["source_sha256"]}, watchdog {d["watchdog_kill"]}.')
lines+=['\nFailed official counts: '+str(failed)+'. Failed probe counts (including any active run): '+str(probes)+'.', '\n## Source and document SHA256\n']
for p in sorted(r.rglob('*')):
 if p.is_file() and (p.parent==r/'source' or (p.parent==r and p.name not in ['HANDOFF.md','FILES.sha256'])):
  lines.append(f'- {p.relative_to(r)}: {hashlib.sha256(p.read_bytes()).hexdigest()}')
lines+=['\nEvery file created by this run, including archived probes, objects, receipts and logs, is hashed in FILES.sha256. FILES.sha256 includes HANDOFF.md and excludes only itself to avoid a circular hash. Prepared environment/ and the prepared Imp probe are not owned. Supplier copies are attributed in SUPPLIER_PROVENANCE.sha256. The new comparison target must be frozen before its proof; TARGET_FREEZE.sha256 records that event.']
(r/'HANDOFF.md').write_text('\n'.join(lines)+'\n')
rows=[]
for p in sorted(r.rglob('*')):
 if not p.is_file() or p.name == 'FILES.sha256' or 'environment' in p.relative_to(r).parts or p==r/'dev/probe/run.py' or p==r/'dev/probe/Imp.lean' or '001-Imp' in p.parts: continue
 rows.append(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(r)))
(r/'FILES.sha256').write_text('\n'.join(rows)+'\n')
