from pathlib import Path
import json,os,subprocess,sys
w=Path(__file__).resolve().parents[2];d=w/'development/local';c=json.loads((d/'environment.json').read_text());env=os.environ.copy();env['LEAN_PATH']=c['LEAN_PATH'];env.pop('LEAN_SYSROOT',None)
name=sys.argv[1];p=(w/'compat'/f'{name}.lean') if name.startswith('Flat') else w/f'{name}.lean';r=subprocess.run([c['tool'],'-DmaxHeartbeats=2000000','--root='+str(p.parent),str(p),'-o',str(d/'objects'/f'{name}.olean')],cwd=p.parent,env=env,text=True,capture_output=True);(d/f'{name}.log').write_text(r.stdout+r.stderr);print(r.stdout+r.stderr);print(name,'EXIT',r.returncode);raise SystemExit(r.returncode)
