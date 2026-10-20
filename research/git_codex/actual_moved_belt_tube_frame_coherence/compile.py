from pathlib import Path
import json,os,subprocess,time,hashlib,sys,datetime
p=Path(__file__).resolve().parent
E=p/'environment.json';e=json.loads(E.read_text());sha=lambda b:hashlib.sha256(b).hexdigest()
for n in sys.argv[1:]:
 s=p/(n+'.lean');before=sha(s.read_bytes());cmd=[e['lean'],'--root='+str(p),str(s),'-o',str(p/'objects'/(n+'.olean'))];start=datetime.datetime.now(datetime.timezone.utc).isoformat();t=time.monotonic();r=subprocess.run(cmd,cwd=p,env=dict(os.environ,LEAN_PATH=e['LEAN_PATH']),capture_output=True,text=True);done=datetime.datetime.now(datetime.timezone.utc).isoformat();out=r.stdout+r.stderr;stem=p/'build'/(n+'-'+str(len(list((p/'build').glob(n+'-*.json')))+1).zfill(3));stem.with_suffix('.log').write_text(out);after=sha(s.read_bytes());stem.with_suffix('.json').write_text(json.dumps(dict(command=cmd,cwd=str(p),started_utc=start,completed_utc=done,source_sha256=before,source_sha256_after=after,source_stable=before==after,environment_sha256=sha(E.read_bytes()),log_sha256=sha(stem.with_suffix('.log').read_bytes()),exit_code=r.returncode,seconds=time.monotonic()-t),indent=2)+'\n');print(out,flush=True);print(n,'EXIT',r.returncode,flush=True)
 if r.returncode:sys.exit(r.returncode)
