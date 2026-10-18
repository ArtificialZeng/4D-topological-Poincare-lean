#!/usr/bin/env python3
import datetime,json,os,pathlib,subprocess,sys
p=pathlib.Path(__file__).resolve().parent
c=json.loads((p/'environment.json').read_text())
s=pathlib.Path(sys.argv[1]);stamp=datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
cmd=[c['LEAN'],'--root='+str(p),str(s),'-o',str(p/'objects'/(s.stem+'.olean'))]
r=subprocess.run(cmd,cwd=p,env=dict(os.environ,LEAN_PATH=c['LEAN_PATH']),text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
b=p/'evidence'/(s.stem+'-'+stamp)
pathlib.Path(str(b)+'.lean').write_text((p/s).read_text())
pathlib.Path(str(b)+'.log').write_text(r.stdout)
pathlib.Path(str(b)+'.json').write_text(json.dumps({'command':cmd,'exit_code':r.returncode,'diagnostics':r.stdout},indent=2)+'\n')
print(r.stdout,end='');print('LEAN_EXIT_CODE='+str(r.returncode));print('EVIDENCE='+str(b))
sys.exit(r.returncode)
