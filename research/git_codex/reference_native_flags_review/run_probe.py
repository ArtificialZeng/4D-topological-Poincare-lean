from pathlib import Path
import os,subprocess,time,json,hashlib
W=Path(__file__).resolve().parent;D=W.parent/'ds006_inherited_rebuild';P=W.parent/'puncture_centered_tube_peer';cfg=json.loads((D/'evidence/environment.json').read_text());reader=W/'Probe.lean'
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','LANG','LC_ALL','TZ'}};env['LEAN_PATH']=str(D/'evidence/objects')+':'+str(P/'evidence/objects')
cmd=[cfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=20000000','--stdin'];s=time.monotonic()
with (W/'probe.log').open('wb') as f:r=subprocess.run(cmd,cwd=W,env=env,input=reader.read_bytes(),stdout=f,stderr=subprocess.STDOUT,timeout=180)
(W/'probe-run.json').write_text(json.dumps({'purpose':'Read-only diagnostic, not target compilation or safety waiver','command':cmd,'LEAN_PATH':env['LEAN_PATH'],'source_sha256':hashlib.sha256(reader.read_bytes()).hexdigest(),'exit_code':r.returncode,'seconds':time.monotonic()-s,'log_sha256':hashlib.sha256((W/'probe.log').read_bytes()).hexdigest()},indent=2))
print('exit',r.returncode)
print((W/'probe.log').read_text()[-3000:] if r.returncode else '\n'.join(x for x in (W/'probe.log').read_text().splitlines() if x.startswith('ROOT\t')))
