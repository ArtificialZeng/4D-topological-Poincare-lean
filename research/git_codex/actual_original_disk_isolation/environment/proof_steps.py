#!/usr/bin/env python3
import pathlib,subprocess,sys,json,hashlib
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for m in ['CollarReadout','AuditExteriorCP1','IsolatedFitting']:
 code=subprocess.call([sys.executable,str(r/'environment/build.py'),m])
 if code:sys.exit(code)
 if m=='AuditExteriorCP1':
  (r/'checkpoint1_objects').mkdir(exist_ok=True)
  modules=[]
  for name in ['IsolationTarget','ExteriorIsolation','AuditExteriorCP1']:
   p=max((r/'build').glob(name+'-*.json'));a=json.loads(p.read_text());assert a['exit_code']==0
   obj=r/'objects'/(name+'.olean');snap=r/'checkpoint1_objects'/obj.name;snap.write_bytes(obj.read_bytes())
   modules.append(dict(module=name,source_sha256=a['source_sha256'],receipt=str(p),receipt_sha256=sha(p),olean_sha256=sha(obj)))
  (r/'CHECKPOINT1.json').write_text(json.dumps(dict(status='EVERY_OPEN_SOURCE_ORIGINAL_EXTERIOR_ISOLATION_KERNEL_STD3_SAFETY_PASS',exteriorIsolationTarget_proved=True,scope='IsolationTarget and ExteriorIsolation; full fitting checked in checkpoint2',modules=modules),indent=2)+'\n')
