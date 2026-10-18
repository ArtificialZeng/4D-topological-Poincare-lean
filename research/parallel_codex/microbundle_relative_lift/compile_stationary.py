from pathlib import Path
import sys,subprocess,json,os,time
W=Path(__file__).resolve().parent
C=json.loads((W/'stationary-environment.json').read_text())
assert len(sys.argv)>1
for n in sys.argv[1:]:
 p=W/(n+'.lean');assert p.is_file()
 env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=C['LEAN_PATH']
 cmd=[C['tool'],'-DmaxHeartbeats=4000000','--root='+str(W),str(p),'-o',str(W/'objects'/(n+'.olean'))]
 t=time.monotonic();r=subprocess.run(cmd,cwd=C['cwd'],env=env,capture_output=True,text=True)
 log=r.stdout+r.stderr;(W/'development'/(n+'.log')).write_text(log)
 (W/'development'/(n+'.run.json')).write_text(json.dumps(dict(command=cmd,exit_code=r.returncode,seconds=time.monotonic()-t,diagnostic_bytes=len(log.encode())),indent=2)+'\n')
 print(n,r.returncode,len(log.encode()),flush=True)
 if r.returncode:print(log,flush=True);raise SystemExit(r.returncode)
