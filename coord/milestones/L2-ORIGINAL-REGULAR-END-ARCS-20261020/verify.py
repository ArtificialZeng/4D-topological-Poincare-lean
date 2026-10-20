from pathlib import Path
import subprocess, json, hashlib, os, time, sys
from datetime import datetime, timezone
p=Path(__file__).resolve().parent
w=p.parents[2]
e=json.loads((p/'environment.json').read_text())
mods=json.loads((p/'modules.json').read_text())+[['Audit',str(p/'Audit.lean')]]
for mod,rel in mods:
 src=Path(rel) if Path(rel).is_absolute() else w/rel
 o=p/'objects'/(mod+'.olean')
 cmd=[e['lean'],'--root='+str(src.parent),str(src),'-o',str(o)]
 start=datetime.now(timezone.utc).isoformat(); t=time.monotonic();sha=hashlib.sha256(src.read_bytes()).hexdigest()
 r=subprocess.run(cmd,cwd=w,env=dict(os.environ,LEAN_PATH=e['LEAN_PATH']),capture_output=True,text=True)
 log=r.stdout+r.stderr; idx=1
 while (p/'build'/f'{mod}-{idx:03d}.json').exists():idx+=1
 stem=p/'build'/f'{mod}-{idx:03d}'
 stem.with_suffix('.log').write_text(log)
 data=dict(module=mod,command=cmd,cwd=str(w),exit_code=r.returncode,started_at=start,finished_at=datetime.now(timezone.utc).isoformat(),seconds=time.monotonic()-t,source_sha256=sha,source_sha256_after=hashlib.sha256(src.read_bytes()).hexdigest(),source_stable=sha==hashlib.sha256(src.read_bytes()).hexdigest(),environment_sha256=hashlib.sha256((p/'environment.json').read_bytes()).hexdigest(),log_path=str(stem.with_suffix('.log')),log_sha256=hashlib.sha256(log.encode()).hexdigest(),olean_path=str(o),olean_sha256=hashlib.sha256(o.read_bytes()).hexdigest() if o.exists() else None)
 stem.with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n')
 print(json.dumps(dict(module=mod,exit_code=r.returncode,seconds=data['seconds'],log_bytes=len(log.encode()),receipt=str(stem.with_suffix('.json')))),flush=True)
 if r.returncode:
  print(log[-12000:],flush=True); sys.exit(r.returncode)
print('SCOPED_ACTUAL_ORIGINAL_END_ARCS_KERNEL_AND_ALL127_AUDIT_PASS',flush=True)
