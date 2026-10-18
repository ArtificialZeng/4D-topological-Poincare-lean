"""Development compiler. Not a release gate; own objects are disposable."""
from pathlib import Path
import json,os,subprocess,sys,time

W=Path(__file__).resolve().parent
ROOT=W.parents[2]
PRIOR=ROOT/'research/parallel_codex/edwards_kirby_derived_handle_pair'
CFG=json.loads((PRIOR/'evidence/environment.json').read_text())
OBJ=W/'development-objects'
OBJ.mkdir(exist_ok=True)
env=os.environ.copy()
env.pop('LEAN_SYSROOT',None)
env.pop('LEAN_SRC_PATH',None)
env['LEAN_PATH']=':'.join([str(OBJ),CFG['LEAN_PATH']])
logs=W/'development-logs'
logs.mkdir(exist_ok=True)
for name in sys.argv[1:]:
    p=W/(name+'.lean')
    source_root=W
    if name=='RectangularHandleGeometry':
        source_root=ROOT/'research/parallel_codex/edwards_kirby_uniform_handle_step'
        p=source_root/(name+'.lean')
    out=OBJ/(name+'.olean')
    cmd=[CFG['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000',
         '--root='+str(source_root),str(p),'-o',str(out)]
    t=time.monotonic()
    run=subprocess.run(cmd,cwd=CFG['cwd'],env=env,capture_output=True,text=True)
    log=run.stdout+run.stderr
    (logs/(name+'.log')).write_text(log)
    print(name,run.returncode,round(time.monotonic()-t,2),flush=True)
    print(log,end='',flush=True)
    if run.returncode:sys.exit(run.returncode)
