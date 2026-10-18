from pathlib import Path
import json,os,subprocess
w=Path(__file__).resolve().parent;e=json.loads((w/'environment.json').read_text());env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=e['LEAN_PATH'];p=w/'BoundaryCompatibleSeed.lean';r=subprocess.run([e['tool'],'--root='+str(w),str(p),'-o',str(w/'objects/BoundaryCompatibleSeed.olean')],cwd=w,env=env,capture_output=True,text=True);(w/'check.log').write_text(r.stdout+r.stderr);print(r.returncode,flush=True);print(r.stdout+r.stderr,flush=True);raise SystemExit(r.returncode)
