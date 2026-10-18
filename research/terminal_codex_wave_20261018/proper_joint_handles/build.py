from pathlib import Path
import json,os,subprocess,sys,time
w=Path(__file__).resolve().parent
cfg=json.loads((w/'environment.json').read_text())
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=cfg['LEAN_PATH']
for name in sys.argv[1:]:
 p=w/(name+'.lean'); out=w/'objects'/(name+'.olean')
 cmd=[cfg['tool'],'-DmaxHeartbeats=2000000','--root='+str(w),str(p),'-o',str(out)]
 start=time.monotonic();run=subprocess.run(cmd,cwd=cfg['cwd'],env=env,capture_output=True,text=True)
 log=run.stdout+run.stderr;(w/'logs'/(name+'.log')).write_text(log)
 (w/'logs'/(name+'.run.json')).write_text(json.dumps(dict(command=cmd,exit_code=run.returncode,seconds=time.monotonic()-start,source=str(p),output=str(out)),indent=2)+'\n')
 print(name,run.returncode,log,flush=True)
 if run.returncode:sys.exit(run.returncode)
