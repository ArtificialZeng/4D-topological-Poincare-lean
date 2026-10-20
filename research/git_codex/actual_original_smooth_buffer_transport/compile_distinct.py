#!/usr/bin/env python3
import os,json,subprocess,time,hashlib,sys
from pathlib import Path
s=Path(__file__).resolve().parent;e=json.loads((s/'environment-distinct.json').read_text());runenv=os.environ.copy();runenv['LEAN_PATH']=e['LEAN_PATH']
for m in sys.argv[1:]:
 old=list((s/'build').glob(m+'-*.json'));num=len(old)+1
 src=s/(m+'.lean');cmd=[e['tool'],'--root='+str(s),str(src),'-o',str(s/'objects'/(m+'.olean'))]
 t=time.monotonic();p=subprocess.run(cmd,cwd=s,env=runenv,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT);dt=time.monotonic()-t
 stem=m+'-'+str(num).zfill(3);(s/'build'/(stem+'.txt')).write_text(p.stdout)
 record={'module':m,'command':cmd,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'exit_code':p.returncode,'seconds':dt,'environment':'environment-distinct.json','log':'build/'+stem+'.txt'}
 (s/'build'/(stem+'.json')).write_text(json.dumps(record,indent=2)+'\n')
 print(m,'EXIT',p.returncode,'seconds',round(dt,3),flush=True)
 if p.stdout: print('\n'.join(p.stdout.splitlines()[:45]),flush=True)
 if p.returncode:sys.exit(p.returncode)
