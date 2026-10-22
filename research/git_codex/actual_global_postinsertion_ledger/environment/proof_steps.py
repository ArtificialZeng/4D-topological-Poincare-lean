#!/usr/bin/env python3
import pathlib,subprocess,sys,json,hashlib
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for m in ['WholeSheetLedgers','AuditPostInsertionCP1','PostInsertionAssembly']:
 code=subprocess.call([sys.executable,str(r/'environment/build.py'),m])
 if code:sys.exit(code)
 if m=='AuditPostInsertionCP1':
  (r/'checkpoint1_objects').mkdir(exist_ok=True);modules=[]
  for name in ['PostInsertionSelfpairTarget','OldRectangle','SelfPairLedger','AuditPostInsertionCP1']:
   p=max((r/'build').glob(name+'-*.json'));a=json.loads(p.read_text());assert a['exit_code']==0
   obj=r/'objects'/(name+'.olean');(r/'checkpoint1_objects'/obj.name).write_bytes(obj.read_bytes())
   modules.append(dict(module=name,source_sha256=a['source_sha256'],receipt=str(p),receipt_sha256=sha(p),olean_sha256=sha(obj)))
  (r/'CHECKPOINT1.json').write_text(json.dumps(dict(status='OLD_RECTANGLE_UNIQUE_PREIMAGE_EXACT_SELFPAIRS_AND_AMBIENT_OPEN_GERMS_KERNEL_STD3_SAFETY_PASS',old_rectangle_unique_preimage_proved=True,selfPairs_equality_proved=True,ambient_open_pair_germs_proved=True,modules=modules),indent=2)+'\n')
