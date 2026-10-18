"""Whole-source development, root's frozen fiber helper plus local consumer."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,subprocess,sys,time
R=Path(__file__).resolve().parent;ROOT=R.parents[3]
AM=ROOT/'research/parallel_codex/ambient_restriction_and_recenter_review'
TF=ROOT/'research/parallel_codex/lashof_time_cover/independent-review'
NB=ROOT/'research/parallel_codex/nearby_immersion_factorization/factorization-independent'
RF=ROOT/'research/parallel_codex/regular_family_fibers/RegularFamilyFibers.lean'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert sha(RF)=='ec01a8b680f59d9652698d1cfc67843b36d1b028ce107143ea8561c3c4b33088'
cfg=json.loads((AM/'evidence/environment.json').read_text())
D=R/'development';D.mkdir(exist_ok=True);i=len(list(D.glob('attempt-*.json')))+1
out=D/f'objects-{i:02d}';out.mkdir()
paths=[str(out),str(AM/'evidence/objects'),str(TF/'evidence/objects'),str(NB/'objects'),*cfg['LEAN_PATH'].split(':')]
paths=list(dict.fromkeys(paths))
assert all('development' not in p for p in paths[1:])
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None);env['LEAN_PATH']=':'.join(paths)
sources=[RF,R/'LocalRegularAmbientFactorization.lean'];runs=[]
for src in sources:
    (D/f'attempt-{i:02d}-{src.stem}.source').write_bytes(src.read_bytes())
    cmd=[cfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(src.parent),str(src),'-o',str(out/(src.stem+'.olean'))]
    t=time.monotonic();p=subprocess.run(cmd,cwd=cfg['cwd'],env=env,capture_output=True,text=True)
    log=p.stdout+p.stderr;(D/f'attempt-{i:02d}-{src.stem}.log').write_text(log)
    runs.append(dict(command=cmd,source_sha256=sha(src),exit_code=p.returncode,seconds=time.monotonic()-t,diagnostics=log))
    print(src.stem,'attempt',i,'exit',p.returncode,flush=True);print(log,flush=True)
    if p.returncode:break
ok=len(runs)==len(sources) and all(r['exit_code']==0 for r in runs)
(D/f'attempt-{i:02d}.json').write_text(json.dumps(dict(status='DEVELOPMENT_ONLY',runs=runs,LEAN_PATH=env['LEAN_PATH'],cwd=cfg['cwd']),indent=2)+'\n')
progress=dict(status='in_progress',milestone='whole_two_source_development_pass' if ok else 'development_type_errors_being_resolved',model='gpt-6.1-sol',model_reasoning_effort='max',write_scope='resume-017 only',development_only=True,source_sha256=sha(sources[-1]),development_attempt=i,development_object=str(out/(sources[-1].stem+'.olean')) if ok else None,fresh_prerequisite_source=str(RF),fresh_prerequisite_independently_accepted=False,final_gate_started=False,global_original_fiber_injectivity_assumed=False,original_poincare_complete=False,updated_utc=datetime.now(timezone.utc).isoformat())
for n in ['PROGRESS.json','progress.json']:(R/n).write_text(json.dumps(progress,indent=2)+'\n')
sys.exit(0 if ok else 1)
