from pathlib import Path
import hashlib,json,sys
R=Path(__file__).resolve().parents[2]
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
p=R/'dev/probe/PROGRESS.json'
d=json.loads(p.read_text()) if p.exists() else {'status':'PARTIAL','items':{},'notes':[]}
if len(sys.argv)>1:d['items'][sys.argv[1]]=sys.argv[2]
if len(sys.argv)>3:d['notes'].append(sys.argv[3])
p.write_text(json.dumps(d,indent=2)+'\n')
lines=['# LEAD-CX-REVIEW-PLACEMENT-R3 handoff','',f"Status **{d['status']}**. Independent review only; original theorem INCOMPLETE.",'','All writes stay in this review scope. No reviewed target is proved or edited; no network, Git state changes, installs, environment edits or sub-agents.','', '## Finished items / remaining work','']
lines += [f'- {k}: {v}' for k,v in d['items'].items()]
lines+=['','## Notes','']+[f'- {n}' for n in d['notes']]
lines+=['','## Official receipts and failed counts','']
mods={}
for f in sorted((R/'build').glob('*.json')):
 j=json.loads(f.read_text());mods.setdefault(j['module'],[]).append(j)
for m,js in mods.items():lines.append(f"- {m}: receipts {[(Path(j['log_path']).stem,j['exit_code']) for j in js]}; failed official={sum(j['exit_code']!=0 for j in js)}.")
if not mods:lines.append('- Reviewer official builds/failures: 0/0.')
lines+=['','## Probe runs (scratch, not official evidence)','']
fail={}
for dr in sorted((R/'dev/probe/runs').iterdir()):
 log=dr/'log.txt'
 if not log.exists():continue
 text=log.read_text();end=text.strip().splitlines()[-1] if text.strip() else 'RUNNING'
 lines.append(f'- {dr.name}: {end}')
 if 'exit=' in end and 'exit=0 ' not in end:fail[dr.name.split('-',1)[1]]=fail.get(dr.name.split('-',1)[1],0)+1
lines += [f'- Failed probes by module: {fail}.','', '## File hashes','', 'CHECKPOINT.sha256 lists every persistent file, including prepared files, receipts, objects, archives and scratch. It excludes itself, HANDOFF.md and HANDOFF.sha256 to avoid cycles. HANDOFF.sha256 binds this handoff and the checkpoint; its own hash is emitted by the checkpoint command.','']
for f in sorted(R.rglob('*')):
 if f.is_file() and f.name not in ['HANDOFF.md','CHECKPOINT.sha256','HANDOFF.sha256']:
  if '/runs/' not in str(f) and '/environment/' not in str(f) and f.suffix not in ['.olean','.ilean','.ir','.server']:
   lines.append(f'- `{f.relative_to(R)}`: `{H(f)}`')
(R/'HANDOFF.md').write_text('\n'.join(lines)+'\n')
files=[f for f in sorted(R.rglob('*')) if f.is_file() and f.name not in ['HANDOFF.md','CHECKPOINT.sha256','HANDOFF.sha256']]
(R/'CHECKPOINT.sha256').write_text(''.join(H(f)+'  '+str(f.relative_to(R))+'\n' for f in files))
(R/'HANDOFF.sha256').write_text(''.join(H(R/f)+'  '+f+'\n' for f in ['HANDOFF.md','CHECKPOINT.sha256']))
print('HANDOFF updated; sidecar sha256',H(R/'HANDOFF.sha256'))
