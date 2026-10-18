from pathlib import Path
import json,subprocess,os,sys,time
W=Path(__file__).resolve().parent
c=json.loads((W/'index-two-development/environment.json').read_text());e=os.environ.copy();e['LEAN_PATH']=c['LEAN_PATH']
m=sys.argv[1];cmd=[c['tool'],'-DautoImplicit=false','--root='+str(W),str(W/(m+'.lean')),'-o',str(W/'index-two-development/objects'/(m+'.olean'))]
t=time.monotonic();r=subprocess.run(cmd,cwd=c['cwd'],env=e,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
(W/'index-two-development'/(m+'.log')).write_text(r.stdout)
(W/'index-two-development'/(m+'-run.json')).write_text(json.dumps({'command':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-t,'diagnostics':r.stdout},indent=2)+'\n')
print(r.stdout);print('EXIT',r.returncode);sys.exit(r.returncode)
