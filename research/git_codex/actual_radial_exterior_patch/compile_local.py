from pathlib import Path
import json, os, subprocess, time, hashlib, sys
p=Path(__file__).resolve().parent
e=json.loads((p/'environment.json').read_text())
(p/'local-build').mkdir(exist_ok=True)
n='NativeOriginalLocalFields'
source=p/(n+'.lean')
source_hash=hashlib.sha256(source.read_bytes()).hexdigest()
cmd=[e['lean'],'--root='+str(p),str(source),'-o',str(p/'objects'/(n+'.olean'))]
t=time.monotonic()
r=subprocess.run(cmd,cwd=p,env=dict(os.environ,LEAN_PATH=e['LEAN_PATH']),capture_output=True,text=True)
stem=p/'local-build'/(n+'-'+str(len(list((p/'local-build').glob(n+'-*.json')))+1).zfill(3))
stem.with_suffix('.log').write_text(r.stdout+r.stderr)
stem.with_suffix('.json').write_text(json.dumps({'command':cmd,'source_sha256':source_hash,'source_sha256_after':hashlib.sha256(source.read_bytes()).hexdigest(),'source_stable':source_hash==hashlib.sha256(source.read_bytes()).hexdigest(),'exit_code':r.returncode,'seconds':time.monotonic()-t,'environment':'environment.json'},indent=2)+'\n')
print(r.stdout+r.stderr,flush=True)
print(n,'EXIT',r.returncode,flush=True)
sys.exit(r.returncode)
