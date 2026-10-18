#!/usr/bin/env python3
import datetime, json, os, pathlib, subprocess, sys
p=pathlib.Path(__file__).resolve().parent
cfg=json.loads((p/'environment-round2.json').read_text())
src=pathlib.Path(sys.argv[1]); stamp=datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S.%fZ')
cmd=[cfg['LEAN'],'--root='+str(p),str(src),'-o',str(p/'objects-round2'/(src.stem+'.olean'))]
r=subprocess.run(cmd,cwd=p,env=dict(os.environ,LEAN_PATH=cfg['LEAN_PATH']),text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
base=p/'evidence-round2'/(src.stem+'-'+stamp)
base.with_suffix('.lean').write_text(src.read_text())
base.with_suffix('.log').write_text(r.stdout)
base.with_suffix('.json').write_text(json.dumps({'command':cmd,'exit_code':r.returncode,'diagnostics':r.stdout},indent=2)+'\n')
print(r.stdout,end=''); print('LEAN_EXIT_CODE='+str(r.returncode)); print('EVIDENCE='+str(base))
sys.exit(r.returncode)
