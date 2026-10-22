#!/usr/bin/env python3
import pathlib,json,subprocess,sys,datetime
r=pathlib.Path(__file__).resolve().parent.parent
modules=['NativeTwistRoomTarget', 'NativeSphereDifferential', 'NativeSphereInverse', 'OriginalMiddleBaseline', 'NativeSphereRoom', 'NativeSphereConsumer', 'AuditNativeSphereRoom', 'OriginalSourceSide', 'NativeNormalFrame', 'OriginalProductBox', 'OriginalMarkedComponents', 'AuditNativeTwistRoom']
results=[]
for m in modules:
 print('BUILD '+m,flush=True)
 code=subprocess.call([sys.executable,str(r/'environment/build.py'),m]);results.append(dict(module=m,exit_code=code))
 if code:break
ok=len(results)==len(modules) and all(x['exit_code']==0 for x in results)
(r/'environment/REBUILD_RESULT.json').write_text(json.dumps(dict(all_pass=ok,results=results,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat()),indent=2)+'\n')
sys.exit(0 if ok else 1)
