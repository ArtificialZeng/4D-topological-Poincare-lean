from pathlib import Path
import json,subprocess,os,sys,time
P=Path(__file__).resolve().parent
c=json.loads((P/'side-doubling-development/environment.json').read_text());e=os.environ.copy();e['LEAN_PATH']=c['LEAN_PATH']
m=sys.argv[1];cmd=[c['tool'],'-DautoImplicit=false','--root='+str(P),str(P/(m+'.lean')),'-o',str(P/'side-doubling-development/objects'/(m+'.olean'))]
t=time.monotonic();r=subprocess.run(cmd,cwd=c['cwd'],env=e,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
(P/'side-doubling-development'/(m+'.log')).write_text(r.stdout)
(P/'side-doubling-development'/(m+'-run.json')).write_text(json.dumps({'command':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-t,'diagnostics':r.stdout},indent=2)+'\n')
print(r.stdout);print('EXIT',r.returncode)
sys.exit(r.returncode)
