from pathlib import Path
import json,os,subprocess
w=Path(__file__).resolve().parent;e=json.loads((w/'environment.json').read_text());env=os.environ.copy();env['LEAN_PATH']=e['LEAN_PATH'];p=subprocess.run([e['tool'],'-DmaxHeartbeats=2000000','--root='+str(w),str(w/'CappedHorizontalFlow.lean'),'-o',str(w/'objects/CappedHorizontalFlow.olean')],env=env,capture_output=True,text=True);(w/'CappedHorizontalFlow.direct.log').write_text(p.stdout+p.stderr);print(p.returncode);print(p.stdout+p.stderr)
