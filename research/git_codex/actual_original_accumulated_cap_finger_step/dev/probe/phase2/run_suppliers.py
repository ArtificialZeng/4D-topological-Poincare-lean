from pathlib import Path
import subprocess,sys,json,time,hashlib
r=Path(__file__).resolve().parents[3]
modules=[('Core','CapFingerCore'),('Main','CapFingerMain'),('Walk','CapFingerFiniteWalk'),('Iteration','CapFingerIteration')]
def run(args):
 p=subprocess.run([sys.executable,*map(str,args)],cwd=r)
 if p.returncode:raise SystemExit(p.returncode)
for i,(stage,mod) in enumerate(modules):
 if i==0:
  p=r/'dev/probe/CapFingerCore-001.json'
  while True:
   try:a=json.loads(p.read_text());break
   except (FileNotFoundError,json.JSONDecodeError):time.sleep(1)
  if a['exit_code']!=0:raise SystemExit(a['exit_code'])
  assert a['source_sha256']==hashlib.sha256((r/'dev/probe'/(mod+'.lean')).read_bytes()).hexdigest()
 else:
  run([r/'dev/probe/phase2/stage_next.py',stage])
  print('PROBE_START',mod,flush=True)
  run([r/'dev/probe/probe.py',mod])
 dst=r/'source'/(mod+'.lean')
 with dst.open('xb') as f:f.write((r/'dev/probe'/(mod+'.lean')).read_bytes())
 print('OFFICIAL_START',mod,flush=True)
 run([r/'environment/build.py',mod])
 run([r/'dev/probe/phase2/record_module.py',mod])
 print('MODULE_COMPLETE',mod,flush=True)
print('SUPPLIERS_SEQUENCE_COMPLETE',flush=True)
