from pathlib import Path
import json,os,subprocess,sys
w=Path(__file__).resolve().parent;e=json.loads((w/'environment.json').read_text());env=os.environ.copy();env['LEAN_PATH']=e['LEAN_PATH']
for n in sys.argv[1:] or ['CappedHorizontalFlow','OriginalBottomTransport']:
 p=subprocess.run([e['tool'],'-DmaxHeartbeats=2000000','--root='+str(w),str(w/(n+'.lean')),'-o',str(w/('objects/'+n+'.olean'))],env=env,capture_output=True,text=True);(w/(n+'.direct.log')).write_text(p.stdout+p.stderr);print(n,p.returncode,flush=True);print(p.stdout+p.stderr,flush=True)
 if p.returncode:sys.exit(p.returncode)
