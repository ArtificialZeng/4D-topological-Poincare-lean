from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parents[1]
receipts=[]
for p in sorted((root/'build').glob('*.json')):
    r=json.loads(p.read_text()); receipts.append(f"- `{p.relative_to(root)}` exit {r['exit_code']}")
probes=[]
for p in sorted((root/'dev/probe/runs').glob('*/log.txt')):
    last=p.read_text().strip().splitlines()[-1]
    probes.append(f"- `{p.parent.name}` {last}")
progress=(root/'dev/PROGRESS.md').read_text()
(root/'HANDOFF.md').write_text('# Request bridge handoff\n\nThe original theorem `poincare_4d_topological` is INCOMPLETE.\nThis packet contains statements and elementary transport only.\n\n'+progress+'\n\n## Official receipts\n\n'+('\n'.join(receipts) or 'None yet.')+'\n\n## Probe record\n\n'+'\n'.join(probes)+'\n\n## Hashes\n\n`FILES.sha256` records every current scope file outside the immutable prepared environment, including this handoff, except the inventory itself. `TARGET_FREEZE.sha256` pins frozen statement sources.\n')
paths=sorted(p for p in root.rglob('*') if p.is_file() and 'environment' not in p.relative_to(root).parts and p.name!='FILES.sha256')
(root/'FILES.sha256').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p.relative_to(root))+'\n' for p in paths))
