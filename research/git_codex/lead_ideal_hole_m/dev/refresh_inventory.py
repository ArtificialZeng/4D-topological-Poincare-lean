from pathlib import Path
import hashlib
preexisting={'TASK.md','environment/build.py','environment/environment.json','dev/probe/run.py','dev/probe/Imp.lean','dev/probe/runs/001-Imp/log.txt','dev/probe/runs/001-Imp/Imp.lean.txt'}
files=sorted(p for p in Path('.').rglob('*') if p.is_file() and p.as_posix() not in preexisting and p.name not in {'HANDOFF.md','SHA256SUMS'})
# HANDOFF history basenames differ, so they remain in the inventory.
h=Path('HANDOFF.md');s=h.read_text();s=s.split('<!-- ARTIFACT_DIGESTS -->')[0]+'<!-- ARTIFACT_DIGESTS -->\n'
s+='\n```text\n'+'\n'.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.as_posix() for p in files)+'\n```\n';h.write_text(s)
files.append(h)
Path('SHA256SUMS').write_text('\n'.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.as_posix() for p in sorted(files))+'\n')
print('Digests refreshed:',len(files))
