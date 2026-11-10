from pathlib import Path
import hashlib, json, re, sys
root = Path(__file__).resolve().parents[2]
status, detail = sys.argv[1:3]
official = [(p, json.loads(p.read_text())) for p in sorted((root/'build').glob('*.json'))]
probes = []
for p in sorted((root/'dev/probe/runs').glob('*/log.txt')):
    m = re.search(r'exit=(-?\d+)', p.read_text())
    if m: probes.append((p.parent.name, int(m[1])))
lines = ['# LEAD-CX-OB-FLATCELL', '', f'Status: {status}', '', detail, '',
         'The original theorem remains INCOMPLETE. No environment/config edits, installs, Git operations or sub-agents were used.', '',
         '## Official builds', '', '| Receipt | Exit | Source SHA256 |', '|---|---|---|']
for p, r in official:
    lines.append(f'| `{p.relative_to(root)}` | {r["exit_code"]} | `{r["source_sha256"]}` |')
lines += ['', '## Failed-build counts by module', '', '| Module | Failed official | Failed probes |', '|---|---|---|']
modules = sorted(set(r['module'] for _, r in official) | set(n.split('-',1)[1] for n,_ in probes))
for n in modules:
    lines.append(f'| `{n}` | {sum(r["exit_code"] != 0 for _,r in official if r["module"] == n)} | {sum(c != 0 for run,c in probes if run.split("-",1)[1] == n)} |')
lines += ['', 'All retained probe runs: ' + ', '.join(f'`{n}`={c}' for n,c in probes) + '.', '',
          '## SHA256 file ledger', '',
          'Every file under this scope except this self-referential handoff and its detached checksum is hashed below. `HANDOFF.sha256` supplies the handoff checksum.', '',
          '| File | SHA256 |', '|---|---|']
for p in sorted(root.rglob('*')):
    if p.is_file() and p.name not in ['HANDOFF.md', 'HANDOFF.sha256']:
        lines.append(f'| `{p.relative_to(root)}` | `{hashlib.sha256(p.read_bytes()).hexdigest()}` |')
handoff = root/'HANDOFF.md'
handoff.write_text('\n'.join(lines)+'\n')
(root/'HANDOFF.sha256').write_text(hashlib.sha256(handoff.read_bytes()).hexdigest()+'  HANDOFF.md\n')
print(status, 'official failures', sum(r['exit_code'] != 0 for _,r in official),
      'probe failures', sum(c != 0 for _,c in probes))
