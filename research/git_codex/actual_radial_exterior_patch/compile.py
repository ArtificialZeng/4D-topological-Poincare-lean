from pathlib import Path
import json,os,subprocess,time,hashlib,sys
from datetime import datetime,timezone
p=Path(__file__).resolve().parent;e=json.loads((p/'environment.json').read_text());(p/'build').mkdir(exist_ok=True)
for n in sys.argv[1:]:
 s=p/(n+'.lean');before=hashlib.sha256(s.read_bytes()).hexdigest();cmd=[e['lean'],'--root='+str(p),str(s),'-o',str(p/'objects'/(n+'.olean'))];t=time.monotonic();r=subprocess.run(cmd,cwd=p,env=dict(os.environ,LEAN_PATH=e['LEAN_PATH']),capture_output=True,text=True);after=hashlib.sha256(s.read_bytes()).hexdigest();stem=p/'build'/(n+'-'+str(1+len(list((p/'build').glob(n+'-*.json')))).zfill(3));log=stem.with_suffix('.log');log.write_text(r.stdout+r.stderr);d={'module':n,'command':cmd,'cwd':str(p),'source_sha256':before,'source_sha256_after':after,'source_stable':before==after,'exit_code':r.returncode,'seconds':time.monotonic()-t,'finished_at':datetime.now(timezone.utc).isoformat(),'log_path':str(log),'log_sha256':hashlib.sha256(log.read_bytes()).hexdigest(),'environment':'environment.json'};stem.with_suffix('.json').write_text(json.dumps(d,indent=2)+'\n');print(r.stdout+r.stderr,flush=True);print(n,'EXIT',r.returncode,flush=True)
 if r.returncode or before!=after:sys.exit(r.returncode or 2)
