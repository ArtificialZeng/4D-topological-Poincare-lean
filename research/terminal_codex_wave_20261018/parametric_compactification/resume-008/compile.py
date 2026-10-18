from pathlib import Path
import datetime,hashlib,json,os,subprocess,sys,time
R=Path(__file__).resolve().parent;ROOT=R.parents[3]
cfg=json.loads((ROOT/'research/parallel_codex/edwards_kirby_periodization/multi-coordinate-independent/environment.json').read_text())
D=R/'development';D.mkdir(exist_ok=True);O=D/'objects';O.mkdir(exist_ok=True)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env['LEAN_PATH']=str(O)+':'+cfg['LEAN_PATH']
for name in sys.argv[1:]:
 p=R/(name+'.lean');out=O/(name+'.olean')
 cmd=[cfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=2000000','--root='+str(R),str(p),'-o',str(out)]
 start=time.monotonic();q=subprocess.run(cmd,cwd=cfg['cwd'],env=env,capture_output=True,text=True);log=q.stdout+q.stderr
 prior=len(list(D.glob(name+'-*.json')));stem=D/(name+'-'+str(prior+1))
 stem.with_suffix('.log').write_text(log);stem.with_suffix('.json').write_text(json.dumps(dict(command=cmd,source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),exit_code=q.returncode,seconds=time.monotonic()-start),indent=2)+'\n')
 print(name,q.returncode,log,flush=True)
 if q.returncode:sys.exit(q.returncode)
