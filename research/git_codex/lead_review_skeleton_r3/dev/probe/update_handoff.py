from pathlib import Path
import hashlib,re,sys
R=Path(__file__).resolve().parents[2]
status=sys.argv[1];note=sys.argv[2]
s=['# LEAD-CX-REVIEW-SKELETON-R3 handoff','',f'Status: **{status}**. Original theorem INCOMPLETE.', '',note,'','No reviewed file, environment or Git state edited; no network, installations or sub-agents. No geometric target proved.','', 'Official review builds: **none**; official failure count: **0**. All Lean checks use the authorized probe runner.','', '## Probe status','', '| Run | Exit |','|---|---:|']
counts={}
for d in sorted((R/'dev/probe/runs').iterdir()):
 p=d/'log.txt'
 if not p.exists():continue
 m=re.search(r'exit=(-?\d+)',p.read_text())
 code=m.group(1) if m else 'RUNNING'
 s.append(f'| {d.name} | {code} |')
 if code not in ['0','RUNNING']:counts[d.name.split('-',1)[1]]=counts.get(d.name.split('-',1)[1],0)+1
s+=['','Failed probes per module (including expected negative tests): '+str(counts)+'. Limits: 15 failed probes / 3 failed official builds per module.','', '## Created-file SHA-256 inventory','', 'HANDOFF.md is this index; its own hash is omitted to avoid self-reference. Pre-existing environment, runner, Imp source and run001 are excluded.','', '| File | sha256 |','|---|---|']
for p in sorted(R.rglob('*')):
 if not p.is_file():continue
 n=str(p.relative_to(R))
 if n=='HANDOFF.md' or n.startswith('environment/') or n in ['dev/probe/run.py','dev/probe/Imp.lean'] or n.startswith('dev/probe/runs/001-Imp/'):continue
 s.append(f'| `{n}` | `{hashlib.sha256(p.read_bytes()).hexdigest()}` |')
(R/'HANDOFF.md').write_text('\n'.join(s)+'\n')
print('HANDOFF',status)
