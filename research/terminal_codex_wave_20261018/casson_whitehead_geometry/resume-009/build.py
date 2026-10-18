from pathlib import Path
import json, os, subprocess, sys, time
W=Path(__file__).resolve().parent
ROOT=W.parents[3]
C=json.loads((ROOT/'research/parallel_codex/edwards_kirby_periodization/cylinder-strip-development/environment.json').read_text())
OBJ=W/'objects'; OBJ.mkdir(exist_ok=True)
EV=W/'evidence'; EV.mkdir(exist_ok=True)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None)
env['LEAN_PATH']=str(OBJ)+':'+str(W.parent/'resume-008/objects-final')+':'+str(W.parent/'resume-007/objects-final')+':'+str(W.parent/'resume-006/objects-final')+':'+str(W.parent/'resume-005/objects-final')+':'+str(W.parent/'resume-004/objects-final')+':'+str(W.parent/'resume-003/objects-final')+':'+C['LEAN_PATH']
env['PATH']=str(Path(C['tool']).parent)+':'+env.get('PATH','')
(W/'environment.json').write_text(json.dumps({**C,'LEAN_PATH':env['LEAN_PATH'],'own_objects':str(OBJ)},indent=2)+'\n')
runs=json.loads((EV/'runs.json').read_text()) if (EV/'runs.json').exists() else []
for m in sys.argv[1:] or ['ClaspBandShear']:
 args=[C['tool']]+(['--profile'] if os.environ.get('CLASP_PROFILE') else [])+['--root='+str(W),str(W/(m+'.lean')),'-o',str(OBJ/(m+'.olean'))]
 t=time.monotonic()
 try:
  p=subprocess.run(args,cwd=C['cwd'],env=env,capture_output=True,text=True,timeout=120);log=p.stdout+p.stderr
 except subprocess.TimeoutExpired as ex:
  log=(ex.stdout or b'')+(ex.stderr or b'')
  if isinstance(log,bytes):log=log.decode(errors='replace')
  log+='\nWHOLE-SOURCE COMPILATION TIMEOUT after 120 seconds; no PASS claimed.\n'
  p=subprocess.CompletedProcess(args,124)
 stage=m+'-'+str(len(runs)+1);(EV/(stage+'.log')).write_text(log)
 runs.append(dict(stage=stage,command=args,exit_code=p.returncode,seconds=time.monotonic()-t,diagnostic_bytes=len(log.encode())))
 (EV/'runs.json').write_text(json.dumps(runs,indent=2)+'\n')
 print(stage,p.returncode,log,flush=True)
 if p.returncode:sys.exit(p.returncode)
