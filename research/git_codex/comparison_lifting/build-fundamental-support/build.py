from pathlib import Path
from datetime import datetime,timezone
import json,os,subprocess,time,hashlib
W=Path(__file__).resolve().parent;P=json.loads((W/'plan.json').read_text());E=json.loads((W/'environment.json').read_text());O=W/'objects';M=Path(E['source_root']);T=Path(E['tool']);env=os.environ.copy();env['LEAN_PATH']=str(O);runs=[]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
(W/'logs').mkdir(exist_ok=True)
for m in P['fresh_order']:
 src=M/Path(*m.split('.')).with_suffix('.lean');obj=O/Path(*m.split('.')).with_suffix('.olean');assert not obj.exists();obj.parent.mkdir(parents=True,exist_ok=True)
 cmd=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=4000000','--root='+str(M),str(src),'-o',str(obj),'-i',str(obj.with_suffix('.ilean'))]
 t=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,text=True,capture_output=True,timeout=240);log=W/'logs'/(m+'.log');log.write_text(r.stdout+r.stderr)
 runs.append({'module':m,'source':str(src),'source_sha256':sha(src),'command':cmd,'cwd':str(W),'exit_code':r.returncode,'seconds':time.monotonic()-t,'log':str(log),'log_sha256':sha(log),'object':str(obj),'object_sha256':sha(obj) if r.returncode==0 else None});(W/'runs.json').write_text(json.dumps(runs,indent=2)+'\n')
 print(m,'EXIT',r.returncode,'seconds',round(runs[-1]['seconds'],2),'diagnostics',len((r.stdout+r.stderr).encode()),flush=True)
 if r.returncode:print(r.stdout+r.stderr,flush=True);raise SystemExit(r.returncode)
s='import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic\nimport Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations\nimport Mathlib.CategoryTheory.Equivalence\nimport Mathlib.CategoryTheory.EqToHom\n#check SSet.FundamentalGroupoid\n#check SSet.mapFundamentalGroupoid\n#check SSet.FundamentalGroupoid.hom_rec\n'
(W/'ImportSmoke.input').write_text(s);t=time.monotonic();r=subprocess.run([str(T),'--stdin'],cwd=W,env=env,input=s,text=True,capture_output=True,timeout=120);(W/'import-smoke.log').write_text(r.stdout+r.stderr);print('SMOKE',r.returncode,r.stdout+r.stderr,flush=True)
res={'status':'NORMAL_IMPORT_SUPPORT_PASS' if r.returncode==0 else 'IMPORT_SMOKE_FAILED','at':datetime.now(timezone.utc).isoformat(),'fresh_files':len(runs),'source_order':P['fresh_order'],'tool':str(T),'LEAN_PATH':str(O),'pinned_Mathlib':str(M),'existing_objects_readonly_reused':True,'shared_cache_mutation':False,'present_sources_rebuilt':False,'fresh_references_not_new_team_math':True,'no_all_owned_or_old_library_audit':True,'import_smoke_exit_code':r.returncode,'import_smoke_seconds':time.monotonic()-t};(W/'RESULT.json').write_text(json.dumps(res,indent=2)+'\n');raise SystemExit(r.returncode)
