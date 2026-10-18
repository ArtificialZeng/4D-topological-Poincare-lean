from pathlib import Path
import json,hashlib,os,subprocess,time,sys
w=Path(__file__).resolve().parent;ev=w/'evidence';e=json.loads((ev/'environment.json').read_text());env=os.environ.copy();env['LEAN_PATH']=e['LEAN_PATH'];rows=json.loads((ev/'dependency-builds.json').read_text());fresh={r['module']:r for r in rows if r['exit_code']==0};sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for n,r0 in fresh.items():
 rel=Path(*n.split('.')).with_suffix('.lean');p=next(Path(d)/rel for d in e['source_search_paths'] if (Path(d)/rel).is_file());sr=p
 for _ in n.split('.'):sr=sr.parent
 o=w/'objects'/rel.with_suffix('.olean');cmd=[e['tool'],'--root='+str(sr),str(p),'-o',str(o)];start=time.monotonic();r=subprocess.run(cmd,cwd=w,env=env,capture_output=True,text=True);log=ev/'dependency-logs'/rel.with_suffix('.log');log.write_text(r.stdout+r.stderr);rec={'module':n,'source':str(p),'source_sha256':sha(p),'command':cmd,'exit_code':r.returncode,'diagnostic_bytes':len((r.stdout+r.stderr).encode()),'warning_count':(r.stdout+r.stderr).count('warning:'),'log':str(log),'seconds':round(time.monotonic()-start,3)}
 if r.returncode==0:rec.update({'object':str(o),'object_sha256':sha(o)})
 rows.append(rec);(ev/'dependency-builds.json').write_text(json.dumps(rows,indent=2)+'\n');print(n,r.returncode,rec['diagnostic_bytes'],flush=True)
 if r.returncode:print(r.stdout+r.stderr);sys.exit(r.returncode)
