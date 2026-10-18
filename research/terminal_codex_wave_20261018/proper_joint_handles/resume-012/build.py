from pathlib import Path
import json,os,subprocess,sys,time,hashlib
r=Path(__file__).resolve().parent;c=json.loads((r/'environment.json').read_text());env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=c['LEAN_PATH']
for name in sys.argv[1:]:
 p=r/(name+'.lean');o=r/'objects'/(name+'.olean');cmd=[c['tool'],'-DmaxHeartbeats=2000000','--root='+str(r),str(p),'-o',str(o)]
 attempt=str(time.time_ns()); (r/'attempts'/(name+'-'+attempt+'.source')).write_bytes(p.read_bytes())
 start=time.monotonic();q=subprocess.run(cmd,cwd=c['cwd'],env=env,capture_output=True,text=True);log=q.stdout+q.stderr
 (r/'attempts'/(name+'-'+attempt+'.log')).write_text(log); (r/'logs'/(name+'.log')).write_text(log);(r/'logs'/(name+'.json')).write_text(json.dumps(dict(command=cmd,exit_code=q.returncode,source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),seconds=time.monotonic()-start),indent=2)+'\n')
 print(name,q.returncode,log,flush=True)
 if q.returncode:sys.exit(q.returncode)
