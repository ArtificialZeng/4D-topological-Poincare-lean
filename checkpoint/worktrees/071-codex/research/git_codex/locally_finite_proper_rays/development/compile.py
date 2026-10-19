from pathlib import Path
import json,os,subprocess,sys,time
W=Path(__file__).resolve().parent.parent
c=json.loads((W/'development/environment.json').read_text())
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
env['LEAN_PATH']=c['LEAN_PATH']
p=W/sys.argv[1];label=sys.argv[2]
t=time.monotonic();r=subprocess.run([c['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(W),str(p),'-o',str(W/'development/objects'/(p.stem+'.olean'))],cwd=W,env=env,text=True,capture_output=True,timeout=300)
(W/'development'/(label+'.log')).write_text(r.stdout+r.stderr)
print('EXIT',r.returncode,'SECONDS',round(time.monotonic()-t,3));print(r.stdout+r.stderr);sys.exit(r.returncode)
