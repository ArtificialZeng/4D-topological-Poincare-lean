"""Recreate local import union and identity shims; never edits dependency sources."""
from pathlib import Path
import hashlib,json,os,subprocess,time
p=Path(__file__).resolve().parent
e=json.loads((p/'environment.json').read_text()); overlay=p/'dependency_objects'
overlay.mkdir(exist_ok=True); (p/'build').mkdir(exist_ok=True)
for root in e['LEAN_PATH'].split(':'):
    if Path(root)==overlay: continue
    for namespace in ('Poincare4D','DifferentialGeometry','Mathlib'):
        d=Path(root)/namespace
        if not d.exists(): continue
        for source in d.rglob('*'):
            if not source.is_file(): continue
            target=overlay/source.relative_to(root)
            if target.exists(): continue
            target.parent.mkdir(parents=True,exist_ok=True)
            target.symlink_to(source)
records=[]
for source in sorted((p/'compatibility').glob('*.lean')):
    command=[e['lean'],'--root='+str(p/'compatibility'),str(source),'-o',str(overlay/(source.stem+'.olean'))]
    start=time.monotonic()
    result=subprocess.run(command,env=dict(os.environ,LEAN_PATH=e['LEAN_PATH']),capture_output=True,text=True)
    records.append(dict(source=str(source.relative_to(p)),sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
        command=command,exit_code=result.returncode,seconds=time.monotonic()-start,output=result.stdout+result.stderr))
    print(source.stem,result.returncode,flush=True)
    if result.returncode:
        print(result.stdout+result.stderr); break
(p/'build/compatibility.json').write_text(json.dumps(records,indent=2)+'\n')
if any(record['exit_code'] for record in records): raise SystemExit(1)
