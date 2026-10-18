import json,os,subprocess,sys
from pathlib import Path
W=Path(__file__).resolve().parent
c=json.loads((W/'environment.json').read_text());env=os.environ.copy();env['LEAN_PATH']=c['LEAN_PATH']
for n in sys.argv[1:]:
 p=subprocess.run([c['tool'],'--root='+str(W),str(W/(n+'.lean')),'-o',str(W/'objects'/(n+'.olean'))],cwd=c['cwd'],env=env,capture_output=True,text=True)
 (W/(n+'.log')).write_text(p.stdout+p.stderr)
 print(n,p.returncode,len((p.stdout+p.stderr).encode()),flush=True)
 if p.returncode:print(p.stdout+p.stderr,flush=True);raise SystemExit(p.returncode)
