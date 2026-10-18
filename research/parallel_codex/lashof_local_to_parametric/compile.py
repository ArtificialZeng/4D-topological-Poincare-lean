from pathlib import Path
import json,os,subprocess,sys
w=Path(__file__).resolve().parent;c=json.loads((w/'environment.json').read_text());env=os.environ.copy();env['LEAN_PATH']=c['LEAN_PATH'];p=w/'FiniteParameterPasting.lean';r=subprocess.run([c['tool'],'-DautoImplicit=false','--root='+str(w),str(p),'-o',str(w/'development-objects/FiniteParameterPasting.olean')],cwd=c['cwd'],env=env,capture_output=True,text=True);(w/'direct.log').write_text(r.stdout+r.stderr);print(r.stdout+r.stderr);print('EXIT',r.returncode);sys.exit(r.returncode)
