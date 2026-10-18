from pathlib import Path
import os,json,subprocess,sys,hashlib,time
W=Path(__file__).resolve().parent.parent
R=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
D=R/'research/parallel_codex/edwards_kirby_periodization'
E=json.loads((D/'radial-fixed-development/environment.json').read_text())
assert hashlib.sha256((D/'RadialFixedExterior.lean').read_bytes()).hexdigest()=='6b2f5a42328b307185dfaab4f7c7057a774fcbaf6049af1c0fcdea993d34a6bd'
assert json.loads((D/'radial-fixed-author-verification.json').read_text())['pass']
source=W/(sys.argv[1] if len(sys.argv)>1 else 'HandleSlabIdentityExtension.lean')
out=W/'resume-005/development'/source.with_suffix('.olean').name
ENV=dict(os.environ,LEAN_PATH=str(out.parent)+':'+str(D/'radial-fixed-development')+':'+E['LEAN_PATH'])
cmd=[E['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(W),str(source),'-o',str(out)]
t=time.monotonic();p=subprocess.run(cmd,cwd=W,env=ENV,capture_output=True,text=True)
log=p.stdout+p.stderr
attempt=1+len(list(out.parent.glob(source.stem+'-attempt-*.log')))
(out.parent/(source.stem+f'-attempt-{attempt:03}.log')).write_text(log)
(out.parent/(source.stem+'.log')).write_text(log)
(out.parent/(source.stem+'-run.json')).write_text(json.dumps({'command':cmd,'exit_code':p.returncode,'seconds':time.monotonic()-t,'diagnostic_bytes':len(log.encode()),'LEAN_PATH':ENV['LEAN_PATH']},indent=2)+'\n')
print(log,end='');print('EXIT',p.returncode);sys.exit(p.returncode)
