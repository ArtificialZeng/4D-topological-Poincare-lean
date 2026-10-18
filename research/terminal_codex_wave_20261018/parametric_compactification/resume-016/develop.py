"""Development only: exact frozen pending ambient/fiber objects, separate outputs."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,subprocess,sys,time
R=Path(__file__).resolve().parent;ROOT=R.parents[3]
AM=ROOT/'research/parallel_codex/ambient_homeomorph_restriction'
TF=ROOT/'research/parallel_codex/lashof_time_cover'
cfg=json.loads((AM/'environment.json').read_text())
assert hashlib.sha256((TF/'ParameterFibers.lean').read_bytes()).hexdigest()=='7dca5d0f8e38fe74d94b84e74e382425a0f9b55b064fb185a7cf9296ee1cccb3'
for n,d in json.loads((AM/'SOURCE_FREEZE.json').read_text())['sources'].items():assert hashlib.sha256(Path(d['source']).read_bytes()).hexdigest()==d['sha256']
D=R/'development';D.mkdir(exist_ok=True);i=len(list(D.glob('compile-*.json')))+1
out=D/f'objects-{i:02d}';out.mkdir()
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None)
env['LEAN_PATH']=':'.join([str(out),str(TF/'development-objects'),cfg['LEAN_PATH']])
src=R/'UniformLocalTimeExtension.lean';(D/f'compile-{i:02d}.source').write_bytes(src.read_bytes())
cmd=[cfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(R),str(src),'-o',str(out/(src.stem+'.olean'))]
t=time.monotonic();p=subprocess.run(cmd,cwd=cfg['cwd'],env=env,capture_output=True,text=True)
log=p.stdout+p.stderr;(D/f'compile-{i:02d}.log').write_text(log)
sha=hashlib.sha256(src.read_bytes()).hexdigest()
(D/f'compile-{i:02d}.json').write_text(json.dumps(dict(status='DEVELOPMENT_ONLY_PENDING_EXACT_PEER_ACCEPTANCE',command=cmd,source_sha256=sha,exit_code=p.returncode,diagnostics=log,seconds=time.monotonic()-t,LEAN_PATH=env['LEAN_PATH'],cwd=cfg['cwd']),indent=2)+'\n')
progress=dict(status='in_progress',milestone='whole_source_development_pass' if p.returncode==0 else 'development_type_errors_being_resolved',model='gpt-6.1-sol',model_reasoning_effort='max',write_scope='resume-016 only',development_only=True,source_sha256=sha,development_attempt=i,development_object=str(out/(src.stem+'.olean')) if p.returncode==0 else None,final_gate_started=False,original_poincare_complete=False,updated_utc=datetime.now(timezone.utc).isoformat())
for n in ['PROGRESS.json','progress.json']:(R/n).write_text(json.dumps(progress,indent=2)+'\n')
print('attempt',i,'exit',p.returncode);print(log);sys.exit(p.returncode)
