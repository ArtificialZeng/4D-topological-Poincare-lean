from pathlib import Path
import os,json,subprocess,sys,hashlib,time
W=Path(__file__).resolve().parent.parent
R=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
E=json.loads((R/'research/parallel_codex/edwards_kirby_periodization/cylinder-strip-development/environment.json').read_text())
prereq=R/'research/parallel_codex/nearby_immersion_factorization'
assert hashlib.sha256((prereq/'CompactLocalHomeomorph.lean').read_bytes()).hexdigest()=='3c25a86d565dc1c51a6ca408ba2d29caab2a2348ceba0780a123fe1a68a39fa0'
assert json.loads((prereq/'author-verification.json').read_text())['pass']
source=W/(sys.argv[1] if len(sys.argv)>1 else 'NearbyRegularImmersion.lean')
out=W/'resume-004/development'/source.with_suffix('.olean').name
ENV=dict(os.environ,LEAN_PATH=str(out.parent)+':'+str(prereq/'development')+':'+E['LEAN_PATH'])
cmd=[E['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(W),str(source),'-o',str(out)]
t=time.monotonic();p=subprocess.run(cmd,cwd=W,env=ENV,capture_output=True,text=True)
log=p.stdout+p.stderr
attempt=1+len(list(out.parent.glob(source.stem+'-attempt-*.log')))
(out.parent/(source.stem+f'-attempt-{attempt:03}.log')).write_text(log)
(out.parent/(source.stem+'.log')).write_text(log)
(out.parent/(source.stem+'-run.json')).write_text(json.dumps({'command':cmd,'exit_code':p.returncode,'seconds':time.monotonic()-t,'diagnostic_bytes':len(log.encode()),'LEAN_PATH':ENV['LEAN_PATH']},indent=2)+'\n')
print(log,end='');print('EXIT',p.returncode);sys.exit(p.returncode)
