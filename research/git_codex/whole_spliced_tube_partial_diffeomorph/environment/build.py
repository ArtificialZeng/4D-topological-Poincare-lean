from pathlib import Path
import subprocess, json, hashlib, os, sys, time
from datetime import datetime, timezone
p=Path(__file__).resolve().parents[1]
e=json.loads((p/'environment/environment.json').read_text());mod=sys.argv[1];src=p/'source'/(mod+'.lean');o=p/'objects'/(mod+'.olean');H=lambda f:hashlib.sha256(Path(f).read_bytes()).hexdigest()
idx=1
while (p/'build'/f'{mod}-{idx:03d}.json').exists():idx+=1
stem=p/'build'/f'{mod}-{idx:03d}';cmd=[e['lean'],'--root='+str(p/'source'),str(src),'-o',str(o)]
t=time.monotonic();start=datetime.now(timezone.utc).isoformat();sha=H(src)
r=subprocess.run(cmd,cwd=p,env=dict(os.environ,LEAN_PATH=e['LEAN_PATH']),capture_output=True,text=True)
log=r.stdout+r.stderr;stem.with_suffix('.log').write_text(log)
d=dict(module=mod,command=cmd,cwd=str(p),started_at=start,finished_at=datetime.now(timezone.utc).isoformat(),exit_code=r.returncode,source_sha256=sha,source_sha256_after=H(src),source_stable=sha==H(src),seconds=time.monotonic()-t,log_path=str(stem.with_suffix('.log')),log_sha256=H(stem.with_suffix('.log')),environment=str(p/'environment/environment.json'),environment_sha256=H(p/'environment/environment.json'),olean_path=str(o),olean_sha256=H(o) if o.exists()else None)
stem.with_suffix('.json').write_text(json.dumps(d,indent=2)+'\n');print(json.dumps({k:d[k]for k in ['module','exit_code','source_stable','seconds','log_path']}));print(log);sys.exit(r.returncode)
