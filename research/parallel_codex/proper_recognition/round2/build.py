from pathlib import Path
import json, os, subprocess, sys
w=Path(__file__).resolve().parent
root=w.parents[3]
tool=root/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
paths=json.loads((w.parent/'evidence/environment.json').read_text())['LEAN_PATH'].split(':')
base=[p for p in paths if '/research/' not in p]
env=os.environ.copy();env['LEAN_PATH']=':'.join([str(w/'objects')]+base)
for name in sys.argv[1:]:
    p=(w/name).resolve()
    cmd=[str(tool),'--root='+str(p.parent),str(p),'-o',str(w/'objects'/(p.stem+'.olean'))]
    r=subprocess.run(cmd,cwd=w,env=env,capture_output=True,text=True)
    (w/'evidence'/(p.stem+'.log')).write_text(r.stdout+r.stderr)
    print(p.name, r.returncode, flush=True)
    if r.stdout or r.stderr:print(r.stdout+r.stderr,flush=True)
    if r.returncode:sys.exit(r.returncode)
