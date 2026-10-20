from pathlib import Path
import json,os,subprocess,time,hashlib,datetime
p=Path(__file__).resolve().parent;e=json.loads((p/'recovery-environment.json').read_text())
(p/'objects').mkdir(exist_ok=True);(p/'build').mkdir(exist_ok=True);(p/'logs').mkdir(exist_ok=True)
records=[]
for n in ['NormalProjectionComplement','Audit']:
 s=p/(n+'.lean');before=hashlib.sha256(s.read_bytes()).hexdigest()
 cmd=[e['lean'],'--root='+str(p),str(s),'-o',str(p/'objects'/(n+'.olean'))]
 t=time.monotonic();z=subprocess.run(cmd,cwd=p,env=dict(os.environ,LEAN_PATH=e['LEAN_PATH']),capture_output=True,text=True)
 log=p/'logs'/(n+'.txt');log.write_text(z.stdout+z.stderr)
 d={'command':cmd,'cwd':str(p),'exit_code':z.returncode,'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'seconds':time.monotonic()-t,'source_sha256':before,'source_stable':before==hashlib.sha256(s.read_bytes()).hexdigest(),'log_path':str(log),'log_sha256':hashlib.sha256(log.read_bytes()).hexdigest()}
 (p/'build'/(n+'.json')).write_text(json.dumps(d,indent=2)+'\n');records.append(d)
 print(n,'EXIT',z.returncode,'seconds',d['seconds'],flush=True)
 if z.returncode or 'warning:' in z.stdout+z.stderr: print(z.stdout+z.stderr);raise SystemExit(z.returncode or 1)
(p/'build/SUMMARY.json').write_text(json.dumps({'status':'ACTUAL_KERNEL_PASS_ROOT_ADMIN_RECOVERY_PENDING_MILESTONE','source_owner':'externalDeepSeek','source_unchanged_from_step_limited_draft':True,'recovery_by':'root Codex; no new model call; original source unmodified','builds':records},indent=2)+'\n')
