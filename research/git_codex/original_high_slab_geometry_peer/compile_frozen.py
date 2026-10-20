from pathlib import Path
import json,os,subprocess,hashlib,time,sys
p=Path(__file__).resolve().parent;e=json.loads((p/'environment.json').read_text());frozen=json.loads((p/'FROZEN_SOURCES.json').read_text());by={x['module']:x for x in frozen}
for n in sys.argv[1:]:
 if n in by:
  f=by[n];source=Path(f['source_path']);h=f['sha256'];assert hashlib.sha256(source.read_bytes()).hexdigest()==h
 else:
  source=p/(n+'.lean');h=hashlib.sha256(source.read_bytes()).hexdigest()
 root=source.parent;cmd=[e['lean'],'--root='+str(root),str(source),'-o',str(p/'objects'/(n+'.olean'))];t=time.monotonic()
 q=subprocess.run(cmd,cwd=root,env=dict(os.environ,LEAN_PATH=e['LEAN_PATH']),capture_output=True,text=True)
 after=hashlib.sha256(source.read_bytes()).hexdigest();stem=p/'build'/(n+'-'+str(len(list((p/'build').glob(n+'-*.json')))+1).zfill(3));stem.with_suffix('.log').write_text(q.stdout+q.stderr)
 rec={'module':n,'command':cmd,'cwd':str(root),'exit_code':q.returncode,'seconds':time.monotonic()-t,'source_sha256':h,'source_sha256_after':after,'source_stable':after==h,'environment':'environment.json','reviewer':'root internal Codex, nonauthor of target sources'}
 stem.with_suffix('.json').write_text(json.dumps(rec,indent=2)+'\n');print(n,'EXIT',q.returncode,'seconds',rec['seconds'],flush=True)
 if q.returncode:print((q.stdout+q.stderr)[:2500],flush=True);sys.exit(q.returncode)
 if 'warning:' in q.stdout+q.stderr:raise RuntimeError('warning requires review '+n)
 assert after==h
