from pathlib import Path
import sys,json,os,subprocess
W=Path(__file__).resolve().parent
c=json.loads((W/'extension-environment.json').read_text());env=os.environ.copy();env['LEAN_PATH']=c['LEAN_PATH']
for name in sys.argv[1:]:
 s=W/(name+'.lean');p=subprocess.run([c['tool'],'--root='+str(W),str(s),'-o',str(W/'extension-objects'/(name+'.olean'))],cwd=c['cwd'],env=env,capture_output=True,text=True)
 (W/(name+'.direct.log')).write_text(p.stdout+p.stderr)
 print(name,p.returncode,len((p.stdout+p.stderr).encode()),flush=True)
 if p.returncode:print(p.stdout+p.stderr,flush=True);raise SystemExit(p.returncode)
