from pathlib import Path
import os,json,subprocess,time,hashlib,sys
p=Path(__file__).resolve().parent;e=json.loads((p/'environment.json').read_text())
mods=sys.argv[1:] or e['compile_order']
for m in mods:
 f=p/'snapshot'/(m+'.lean');before=hashlib.sha256(f.read_bytes()).hexdigest();cmd=[e['lean'],'--root='+str(p/'snapshot'),str(f),'-o',str(p/'objects'/(m+'.olean'))]
 started=time.monotonic();r=subprocess.run(cmd,cwd=p/'snapshot',env=dict(os.environ,LEAN_PATH=e['LEAN_PATH']),capture_output=True,text=True)
 stem=p/'build'/(m+'-'+str(len(list((p/'build').glob(m+'-*.json')))+1).zfill(3));after=hashlib.sha256(f.read_bytes()).hexdigest()
 stem.with_suffix('.log').write_text(r.stdout+r.stderr);stem.with_suffix('.json').write_text(json.dumps({'module':m,'command':cmd,'source_sha256':before,'source_sha256_after':after,'source_stable':before==after,'exit_code':r.returncode,'seconds':time.monotonic()-started,'environment':'environment.json'},indent=2)+'\n')
 print(m,'EXIT',r.returncode,'SECONDS',round(time.monotonic()-started,3),flush=True)
 if r.returncode:print(r.stdout+r.stderr,flush=True);sys.exit(r.returncode)
