from pathlib import Path
import sys,json,os,subprocess,time
W=Path(__file__).resolve().parent
c=json.loads((W/'environment.json').read_text());env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=c['LEAN_PATH']
for n in sys.argv[1:]:
 p=W/(n+'.lean');cmd=[c['tool'],'-DautoImplicit=false','-DmaxHeartbeats=2000000','--root='+str(W),str(p),'-o',str(W/'objects'/(n+'.olean'))];st=time.monotonic();r=subprocess.run(cmd,cwd=c['cwd'],env=env,capture_output=True,text=True);log=r.stdout+r.stderr;(W/'development'/(n+'.log')).write_text(log);(W/'development'/(n+'.run.json')).write_text(json.dumps(dict(command=cmd,exit_code=r.returncode,diagnostic_bytes=len(log.encode()),seconds=time.monotonic()-st),indent=2)+'\n');print(n,r.returncode,len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);raise SystemExit(r.returncode)
