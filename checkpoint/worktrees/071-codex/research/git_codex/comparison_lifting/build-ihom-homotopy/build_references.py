from pathlib import Path
import json,subprocess,time,os
b=Path(__file__).resolve().parent;e=json.loads((b/'environment.json').read_text());tool=e['tool'];M=Path(e['source_root']);env=os.environ.copy();env['LEAN_PATH']=str(Path(tool).parent.parent/'lib/lean')+':'+str(b/'objects');runs=[]
for m in e['source_order']:
 s=M/Path(*m.split('.')).with_suffix('.lean');o=b/'objects'/Path(*m.split('.')).with_suffix('.olean');o.parent.mkdir(parents=True,exist_ok=True);cmd=[tool,'-DautoImplicit=false','--root='+str(M),str(s),'-o',str(o)];t=time.time();r=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True);log=b/(m+'.log');log.write_text(r.stdout);runs.append({'module':m,'command':cmd,'exit_code':r.returncode,'duration_seconds':time.time()-t,'log':str(log)});(b/'reference-build-runs.json').write_text(json.dumps(runs,indent=2));print(m,r.returncode,flush=True)
 if r.returncode:print(r.stdout,flush=True);raise SystemExit(r.returncode)
