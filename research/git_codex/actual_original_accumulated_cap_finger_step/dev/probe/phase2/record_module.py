from pathlib import Path
import json,hashlib,sys
r=Path(__file__).resolve().parents[3]
m=sys.argv[1]
p=sorted((r/'build').glob(m+'-*.json'))[-1];a=json.loads(p.read_text())
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert a['exit_code']==0 and a['source_sha256']==h(r/'source'/(m+'.lean'))
for line in (r/'TARGET_FREEZE.sha256').read_text().splitlines():
 sha,f=line.split('  ',1);assert h(r/f)==sha
old=r/'HANDOFF.md';n=len(list((r/'dev/probe/phase2').glob('handoff-*.md')))
(r/'dev/probe/phase2'/f'handoff-{n:03d}.md').write_bytes(old.read_bytes())
with old.open('a') as f:f.write(f'\n- Official PASS: `{m}`, `{p.name}`, exit 0, source SHA-256 `{a["source_sha256"]}`. Frozen hashes rechecked.\n')
(r/'HANDOFF.sha256').write_text(h(old)+'  HANDOFF.md\n')
print(m,'recorded')
