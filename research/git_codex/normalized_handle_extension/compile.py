from pathlib import Path
import hashlib,json,os,subprocess,time
W=Path(__file__).resolve().parent;cfg=json.loads((W/'environment.json').read_text())
D=W/'development';D.mkdir(exist_ok=True);A=D/f'attempt-{1+len(list(D.glob("attempt-*"))):03}';A.mkdir()
OBJ=A/'objects';OBJ.mkdir()
p=W/'NormalizedHandleExtension.lean';(A/'NormalizedHandleExtension.source').write_bytes(p.read_bytes())
env=os.environ.copy()
for k in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
env['LEAN_PATH']=str(OBJ)+':'+cfg['LEAN_PATH']
cmd=[cfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(W),str(p),'-o',str(OBJ/'NormalizedHandleExtension.olean')]
t=time.monotonic();q=subprocess.run(cmd,cwd=W,env=env,capture_output=True,text=True)
log=q.stdout+q.stderr;(A/'compile.log').write_text(log)
(A/'run.json').write_text(json.dumps(dict(command=cmd,cwd=str(W),source=str(p),source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),exit_code=q.returncode,output_bytes=len(log.encode()),seconds=time.monotonic()-t,formal_prerequisites_all_accepted=False),indent=2)+'\n')
print(A);print(log);raise SystemExit(q.returncode)
