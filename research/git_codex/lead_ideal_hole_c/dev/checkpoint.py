from pathlib import Path
import json,hashlib,re,sys,collections
root=Path(__file__).resolve().parent.parent
last=sys.argv[1]
receipts=[(p,json.loads(p.read_text())) for p in sorted((root/'build').glob('*.json'))]
counts=collections.defaultdict(lambda:[0,0])
for p,d in receipts:
    if d['exit_code']: counts[d['module']][0]+=1
for p in (root/'dev/probe/runs').iterdir():
    log=(p/'log.txt').read_text()
    m=re.search(r'exit=(-?\d+) killed=',log)
    if m and int(m[1]):counts[p.name.split('-',1)[1]][1]+=1
status = 'DONE for the frozen (C′) leaf. The original theorem remains INCOMPLETE.' if last.startswith('DONE') else 'IN PROGRESS. Original theorem and frozen (C′) remain INCOMPLETE until the exact gate passes.'
s='# LEAD-CX-HOLE-C checkpoint — follow-up 1\n\nStatus: '+status+'\n\nLast checkpoint: '+last+'\n\nThe accepted prior report and handoff are preserved in `dev/REPORT-before-followup1.md` and `dev/HANDOFF-before-followup1.md`. The follow-up requires continued assembly, without stopping merely for length or an unassembled obligation.\n\n## Official receipts\n\n| Receipt | Exit |\n|---|---:|\n'
for p,d in receipts:s+=f'| `build/{p.name}` | {d["exit_code"]} |\n'
s+='\n## Failure counters\n\n| Module | Official failures | Probe failures |\n|---|---:|---:|\n'
for m in sorted(set(counts)|set(d['module'] for _,d in receipts)):
    a,b=counts[m];s+=f'| `{m}` | {a} | {b} |\n'
s+='\n## Final source hashes at this checkpoint\n\n| Source | SHA-256 |\n|---|---|\n'
for p in sorted((root/'source').glob('*.lean')):s+=f'| `source/{p.name}` | `{hashlib.sha256(p.read_bytes()).hexdigest()}` |\n'
s+='\nREPORT.md SHA-256: `'+hashlib.sha256((root/'REPORT.md').read_bytes()).hexdigest()+'`.\n\nOpen points: none for idealHoleCTarget after the exact gate passes. This leaf does not complete the original theorem.\n'
s+='\nAll scope files, including this handoff, are hashed by `SHA256SUMS` (the inventory itself is excluded to avoid self-reference).\n'
(root/'HANDOFF.md').write_text(s)
paths=[p for p in sorted(root.rglob('*')) if p.is_file() and p.name!='SHA256SUMS']
(root/'SHA256SUMS').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(root))+'\n' for p in paths))
print('CHECKPOINT',last,'files',len(paths))
