from pathlib import Path
import json, os, subprocess, time, hashlib, sys
p=Path(__file__).resolve().parent
e=json.loads((p/'environment.json').read_text())
for n in sys.argv[1:]:
 source=p/'snapshot'/(n+'.lean') if n!='Audit' else p/(n+'.lean')
 cmd=[e['lean'],'--root='+str(source.parent),str(source),'-o',str(p/'objects'/(n+'.olean'))]
 t=time.monotonic();r=subprocess.run(cmd,cwd=source.parent,env=dict(os.environ,LEAN_PATH=e['LEAN_PATH']),capture_output=True,text=True)
 stem=p/'build'/(n+'-'+str(len(list((p/'build').glob(n+'-*.json')))+1).zfill(3))
 stem.with_suffix('.log').write_text(r.stdout+r.stderr)
 stem.with_suffix('.json').write_text(json.dumps({'command':cmd,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'exit_code':r.returncode,'seconds':time.monotonic()-t,'warnings':(r.stdout+r.stderr).lower().count('warning:'),'environment':'environment.json'},indent=2)+'\n')
 print(r.stdout+r.stderr,flush=True);print(n,'EXIT',r.returncode,flush=True)
 if r.returncode:sys.exit(r.returncode)
