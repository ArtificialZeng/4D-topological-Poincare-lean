from pathlib import Path
import sys,json,os,subprocess
W=Path(__file__).resolve().parent
c=json.loads((W/'environment.json').read_text()); env=os.environ.copy(); env['LEAN_PATH']=c['LEAN_PATH']
for name in sys.argv[1:]:
 s=W/(name+'.lean'); out=W/'objects'/(name+'.olean'); out.parent.mkdir(parents=True,exist_ok=True)
 p=subprocess.run([c['tool'],'--root='+str(W),str(s),'-o',str(out)],cwd=c['cwd'],env=env,capture_output=True,text=True)
 log=p.stdout+p.stderr; (W/(name+'.direct.log')).write_text(log)
 print(name,p.returncode,len(log.encode()),flush=True)
 if p.returncode: print(log,flush=True); raise SystemExit(p.returncode)
