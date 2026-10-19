from pathlib import Path
import sys,json,subprocess,hashlib,time,datetime,os
w=Path(__file__).resolve().parent;b=w/'build';env=json.loads((b/'environment.json').read_text())
name=sys.argv[1];tag=sys.argv[2];src=(w/'inputs'/(name+'.lean')) if name=='DS031Section' else w/(name+'.lean')
(b/(tag+'.source.lean')).write_bytes(src.read_bytes())
argv=[env['tool'],'-DautoImplicit=false','-DmaxHeartbeats=1200000','--root='+str(src.parent),str(src),'-o',str(b/'objects'/(name+'.olean'))]
t=time.monotonic();p=subprocess.run(argv,cwd=w,env={**os.environ,'LEAN_PATH':env['LEAN_PATH']},stdout=subprocess.PIPE,stderr=subprocess.STDOUT);(b/(tag+'.log')).write_bytes(p.stdout)
r={'command':argv,'environment':str(b/'environment.json'),'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'exit_code':p.returncode,'seconds':time.monotonic()-t,'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'log_sha256':hashlib.sha256(p.stdout).hexdigest()};(b/(tag+'.json')).write_text(json.dumps(r,indent=2));print(json.dumps(r));print(p.stdout.decode(errors='replace'));sys.exit(p.returncode)
