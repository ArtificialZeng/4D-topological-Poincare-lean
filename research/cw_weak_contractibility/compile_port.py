from pathlib import Path
import json,os,subprocess,time,hashlib,sys
s=Path(__file__).resolve().parent;r=s.parents[1];p=s/'port';(s/'logs').mkdir(exist_ok=True)
env=os.environ.copy();env['PATH']=str(r/'toolchains/lean-4.35.0-darwin_aarch64/bin')+':'+env['PATH'];base=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=r/'stable435/formal',env=env,text=True).strip();env['LEAN_PATH']=str(p)+':'+base
rf=s/'port-results.json';results=json.loads(rf.read_text()) if rf.exists() and '--fresh' not in sys.argv else {}
for m in json.loads((s/'module-order.json').read_text()):
 f=p/(m.replace('.','/')+'.lean');sha=hashlib.sha256(f.read_bytes()).hexdigest()
 if results.get(m,{}).get('exit_code')==0 and results[m]['sha256']==sha:continue
 start=time.monotonic();q=subprocess.run([str(r/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'),'--root='+str(p),str(f),'-o',str(f.with_suffix('.olean'))],cwd=r/'stable435/formal',env=env,text=True,capture_output=True)
 log=q.stdout+q.stderr;(s/'logs'/(m+'.log')).write_text(log);results[m]={'exit_code':q.returncode,'sha256':sha,'seconds':round(time.monotonic()-start,3)};rf.write_text(json.dumps(results,indent=2)+'\n')
 print(m,q.returncode,flush=True)
 if q.returncode:print(log,flush=True);raise SystemExit(q.returncode)
