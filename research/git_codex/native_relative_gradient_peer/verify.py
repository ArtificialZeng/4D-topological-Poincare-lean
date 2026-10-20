from pathlib import Path
import json,subprocess,os,hashlib,time,sys
p=Path(__file__).resolve().parent;e=json.loads((p/'environment.json').read_text());(p/'objects').mkdir(exist_ok=True);(p/'build').mkdir(exist_ok=True)
mods=e['compile_order']
for m in mods:
 s=p/'snapshot'/(m+'.lean');cmd=[e['lean'],'--root='+str(p/'snapshot'),str(s),'-o',str(p/'objects'/(m+'.olean'))]
 h=hashlib.sha256(s.read_bytes()).hexdigest();t=time.monotonic();r=subprocess.run(cmd,cwd=p/'snapshot',env=dict(os.environ,LEAN_PATH=e['LEAN_PATH']),text=True,capture_output=True)
 log=r.stdout+r.stderr;stem=p/'build'/m;stem.with_suffix('.log').write_text(log)
 stem.with_suffix('.json').write_text(json.dumps(dict(module=m,command=cmd,source_sha256=h,source_sha256_after=hashlib.sha256(s.read_bytes()).hexdigest(),seconds=time.monotonic()-t,exit_code=r.returncode,warning_count=log.count(': warning:'),environment='environment.json'),indent=2)+'\n')
 print(m,'EXIT',r.returncode,'WARNINGS',log.count(': warning:'),flush=True)
 if r.returncode or ': warning:' in log:print(log,flush=True);sys.exit(r.returncode or 1)
