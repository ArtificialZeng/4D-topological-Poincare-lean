from pathlib import Path
import datetime,hashlib,json,os,subprocess,sys,time
p=Path(__file__).resolve().parent
d=json.loads((p/'environment.json').read_text())
n=sys.argv[1]; tag=sys.argv[2]
s=p/(n+'.lean'); out=p/'build'/(n+'-'+tag)
h=hashlib.sha256(s.read_bytes()).hexdigest()
env=os.environ.copy();env['LEAN_PATH']=d['LEAN_PATH']
argv=[d['lean'],'--root='+str(p),str(s),'-o',str(p/'objects'/(n+'.olean'))]
t=time.monotonic()
r=subprocess.run(argv,cwd=p,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
log=out.with_suffix('.log');log.write_text(r.stdout)
a=hashlib.sha256(s.read_bytes()).hexdigest()
receipt={'command':argv,'cwd':str(p),'source_sha256':h,'source_sha256_after':a,'source_stable':h==a,'exit_code':r.returncode,'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'seconds':time.monotonic()-t,'log_path':str(log),'log_sha256':hashlib.sha256(log.read_bytes()).hexdigest()}
out.with_suffix('.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(r.stdout);print(json.dumps(receipt));sys.exit(r.returncode)
