from pathlib import Path
import hashlib,json,re,sys
root=Path(__file__).resolve().parents[1]
state=sys.argv[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
receipts=[]
for p in sorted((root/'build').glob('*.json')):
 j=json.loads(p.read_text());receipts.append((p.name,j['exit_code']))
counts={}
for p in sorted((root/'dev/probe/runs').glob('*/log.txt')):
 m=re.search(r'exit=(-?\d+) killed=(\S+)',p.read_text())
 if m:
  name=p.parent.name.split('-',1)[1];v=counts.setdefault(name,[0,0]);v[int(m[1])!=0 or m[2]!='None']+=1
s='# LEAD-CX-ROW7-ADAPTERS handoff\n\n'+state+'\n\n## Official receipts\n\n'
s+='\n'.join(f'- `{p}` exited {e}.' for p,e in receipts) if receipts else 'No official build yet.'
s+='\n\nFailed official builds '+str(sum(e!=0 for _,e in receipts))+'.\n\n## Probe counts\n\n| Module | Passed | Failed |\n|---|---|---|\n'
s+='\n'.join(f'| `{k}` | {v[0]} | {v[1]} |' for k,v in counts.items())
s+='\n\n## File hashes\n\nAll scoped regular files are hashed below except this handoff and the detached manifest. FILES.sha256 additionally hashes HANDOFF.md and excludes itself to avoid self-reference. Prepared environment files are included for integrity and remain read-only.\n\n```text\n'
files=[p for p in sorted(root.rglob('*')) if p.is_file() and p.name not in {'HANDOFF.md','FILES.sha256'}]
s+='\n'.join(sha(p)+'  '+str(p.relative_to(root)) for p in files)+'\n```\n'
(root/'HANDOFF.md').write_text(s)
files=[p for p in sorted(root.rglob('*')) if p.is_file() and p.name!='FILES.sha256']
(root/'FILES.sha256').write_text('\n'.join(sha(p)+'  '+str(p.relative_to(root)) for p in files)+'\n')
print('HANDOFF_UPDATED',sha(root/'HANDOFF.md'))
