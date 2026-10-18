from pathlib import Path
import json,os,subprocess,sys
w=Path(__file__).resolve().parent;e=json.loads((w/'evidence/environment.json').read_text());env=os.environ.copy();env['LEAN_PATH']=e['LEAN_PATH']
for name in sys.argv[1:]:
 p=w/name;cmd=[e['tool'],'--root='+str(w),str(p),'-o',str(w/'objects'/(p.stem+'.olean'))]
 r=subprocess.run(cmd,cwd=w,env=env,capture_output=True,text=True);(w/'evidence'/(p.stem+'.log')).write_text(r.stdout+r.stderr);print(p.name,r.returncode,flush=True)
 if r.stdout or r.stderr:print(r.stdout+r.stderr,flush=True)
 if r.returncode:sys.exit(r.returncode)
