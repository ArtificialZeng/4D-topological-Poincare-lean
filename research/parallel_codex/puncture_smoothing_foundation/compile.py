from pathlib import Path
import os,json,subprocess,sys,hashlib
w=Path(__file__).resolve().parent
cfg=json.loads((w/'environment.json').read_text())
env=os.environ.copy();env['LEAN_PATH']=cfg['LEAN_PATH']
src=w/sys.argv[1]
obj=w/'objects'/(src.stem+'.olean')
cmd=[cfg['tool'],'--root='+str(w),str(src),'-o',str(obj)]
r=subprocess.run(cmd,cwd=w,env=env,capture_output=True,text=True)
(w/'evidence'/(src.stem+'.log')).write_text(r.stdout+r.stderr)
meta={'source':str(src),'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'command':cmd,'exit_code':r.returncode}
if r.returncode==0: meta['object_sha256']=hashlib.sha256(obj.read_bytes()).hexdigest()
(w/'evidence'/(src.stem+'.json')).write_text(json.dumps(meta,indent=2)+'\n')
print(r.stdout+r.stderr,end='');print('exit_code:',r.returncode);sys.exit(r.returncode)
