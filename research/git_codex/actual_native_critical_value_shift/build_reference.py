from pathlib import Path
import json,os,subprocess,time,hashlib,sys
p=Path(__file__).resolve().parent
e=json.loads((p/'environment.json').read_text())
r=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry')
(p/'build').mkdir(exist_ok=True)
for n in sys.argv[1:]:
 src=r/Path(n.replace('.','/')).with_suffix('.lean');obj=p/'dependency_objects'/Path(n.replace('.','/')).with_suffix('.olean');obj.parent.mkdir(parents=True,exist_ok=True)
 h=hashlib.sha256(src.read_bytes()).hexdigest();cmd=[e['lean'],'--root='+str(r),str(src),'-o',str(obj)]
 t=time.monotonic();z=subprocess.run(cmd,cwd=r,env=dict(os.environ,LEAN_PATH=e['LEAN_PATH']),capture_output=True,text=True)
 stem=p/'build'/('reference-'+n.split('.')[-1]);stem.with_suffix('.log').write_text(z.stdout+z.stderr);stem.with_suffix('.json').write_text(json.dumps({'source':str(src),'source_sha256':h,'source_sha256_after':hashlib.sha256(src.read_bytes()).hexdigest(),'command':cmd,'exit_code':z.returncode,'seconds':time.monotonic()-t},indent=2)+'\n')
 print(z.stdout+z.stderr,flush=True);print(n,'EXIT',z.returncode,flush=True)
 if z.returncode:sys.exit(z.returncode)
