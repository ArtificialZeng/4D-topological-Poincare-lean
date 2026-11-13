from pathlib import Path
import hashlib,re,sys
root=Path(__file__).resolve().parents[2]
status,note=sys.argv[1:3]
lines=['# LEAD-CX-REVIEW-ALPHA-BETA handoff','',f'Status **{status}**. Original theorem INCOMPLETE.','',note,'','Official reviewer builds 0. Official failures 0. Lean probes use the two prepared runners with unchanged 240-second and 8-GiB caps.','', '| Environment and run | Exit |','|---|---:|']
counts={}
for prefix in ['', 'ideal_side/']:
 for d in sorted((root/prefix/'dev/probe/runs').iterdir()):
  p=d/'log.txt'
  if not p.exists():continue
  m=re.search(r'exit=(-?\d+)',p.read_text());code=m.group(1) if m else 'RUNNING'
  lines.append(f'| `{prefix}{d.name}` | {code} |')
  if code not in ['0','RUNNING']:
   key=prefix+d.name.split('-',1)[1];counts[key]=counts.get(key,0)+1
lines+=['','Failed probes per module '+str(counts)+'. Limits remain 15 failed probes and 3 failed official builds per module.','', '## Created-file SHA-256 inventory','', 'This index excludes its own hash. Pre-existing environments, runners, Imp sources and Imp run archives are excluded.','', '| File | sha256 |','|---|---|']
for p in sorted(root.rglob('*')):
 if not p.is_file():continue
 n=str(p.relative_to(root));local=n.removeprefix('ideal_side/')
 if n=='HANDOFF.md' or local.startswith('environment/') or local in ['dev/probe/run.py','dev/probe/Imp.lean'] or ('/runs/' in local and '-Imp/' in local):continue
 lines.append(f'| `{n}` | `{hashlib.sha256(p.read_bytes()).hexdigest()}` |')
(root/'HANDOFF.md').write_text('\n'.join(lines)+'\n')
print('HANDOFF',status)
