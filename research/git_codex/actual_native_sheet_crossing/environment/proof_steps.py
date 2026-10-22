#!/usr/bin/env python3
import pathlib,subprocess,sys,json,hashlib
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for m in ['NativeCrossing','AuditCrossingCP1','CrossingAssembly']:
 code=subprocess.call([sys.executable,str(r/'environment/build.py'),m])
 if code:sys.exit(code)
 if m=='AuditCrossingCP1':
  (r/'checkpoint1_objects').mkdir(exist_ok=True);modules=[]
  for name in ['SheetCrossingTarget','CombinedCrossingTarget','ModelComplement','OriginalSheetBridge','AuditCrossingCP1']:
   p=max((r/'build').glob(name+'-*.json'));a=json.loads(p.read_text());assert a['exit_code']==0
   obj=r/'objects'/(name+'.olean');(r/'checkpoint1_objects'/obj.name).write_bytes(obj.read_bytes())
   modules.append(dict(module=name,source_sha256=a['source_sha256'],receipt=str(p),receipt_sha256=sha(p),olean_sha256=sha(obj)))
  (r/'CHECKPOINT1.json').write_text(json.dumps(dict(status='SCALED_MODEL_COMPLEMENT_AND_ORIGINAL_WHOLE_SPHERE_NATIVE_RANGE_BRIDGE_KERNEL_STD3_SAFETY_PASS',scaled_model_complement_proved=True,actual_open_sheet_germ_original_sphere_range_proved=True,modules=modules),indent=2)+'\n')
