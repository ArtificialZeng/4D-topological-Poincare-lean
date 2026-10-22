#!/usr/bin/env python3
"""One coherent bounded topological rebuild, with individually retained attempts."""
import datetime,json,pathlib,subprocess,sys,time
root=pathlib.Path(__file__).resolve().parent.parent
modules=['ClosedPatchTarget','PatchCutoff','PatchDifferential','PatchEmbedding','PatchIncidence','PatchGeometry','PatchCP1','AuditClosedCP1','PatchNormalZero','PatchQuotient','PatchActualQuotient','PatchReadingSmooth','PatchZeroDifferential','PatchCP2','ClosedPatchFinal','AuditClosedPatch']
results=[]
for m in modules:
    print('BUILD '+m,flush=True)
    code=subprocess.call([sys.executable,str(root/'environment/build.py'),m])
    results.append(dict(module=m,exit_code=code))
    if code:break
(root/'environment/REBUILD_RESULT.json').write_text(json.dumps(dict(finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),results=results,all_pass=len(results)==len(modules) and all(x['exit_code']==0 for x in results)),indent=2)+'\n')
sys.exit(0 if len(results)==len(modules) and all(x['exit_code']==0 for x in results) else 1)
