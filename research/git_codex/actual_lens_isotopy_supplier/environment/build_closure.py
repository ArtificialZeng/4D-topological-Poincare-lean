from pathlib import Path
import json,subprocess,sys,time,hashlib
p=Path(__file__).resolve().parent.parent
items=json.loads((p/'environment/CLOSURE.json').read_text())['ordered_modules']
start=time.monotonic()
for i,row in enumerate(items):
 if time.monotonic()-start>1800:raise SystemExit('TOTAL_BUDGET_1800_SECONDS; preserve remaining modules unbuilt')
 src=p/'dependency_sources'/(row['module'].replace('.','/')+'.lean')
 digest=hashlib.sha256(src.read_bytes()).hexdigest()
 prior=[json.loads(x.read_text()) for x in (p/'build').glob(row['module'].replace('.','__')+'-*.json')]
 if any(r.get('exit_code')==0 and r.get('source_sha256')==digest and r.get('source_sha256_after')==digest for r in prior):
  print('REUSE_CURRENT_SUCCESS',row['module'],flush=True);continue
 print('CLOSURE',i+1,'/',len(items),row['module'],flush=True)
 r=subprocess.run([sys.executable,str(p/'environment/dependency_build.py'),row['module']],cwd=p)
 if r.returncode:raise SystemExit(r.returncode)
print('MINIMAL_CLOSURE_ALL23_COMPILED',flush=True)
