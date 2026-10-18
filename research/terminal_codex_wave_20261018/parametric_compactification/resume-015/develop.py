"""Development compile only. Root2 prerequisite peer acceptance may be pending.
Every attempt gets a separate output/log; no previous file is overwritten.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, subprocess, sys, time
R = Path(__file__).resolve().parent; ROOT = R.parents[3]
A = ROOT / 'research/parallel_codex/edwards_kirby_local_ambient_extension'
cfg = json.loads((A / 'development-environment.json').read_text())
D = R / 'development'; D.mkdir(exist_ok=True)
i = len(list(D.glob('compile-*.json'))) + 1
out = D / f'objects-{i:02d}'; out.mkdir()
env = os.environ.copy(); env.pop('LEAN_SYSROOT', None); env.pop('LEAN_SRC_PATH', None)
env['LEAN_PATH'] = str(out) + ':' + cfg['LEAN_PATH']
src = R / 'RecenteredLocalAmbientExtension.lean'
cmd = [cfg['tool'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000', '--root=' + str(R), str(src), '-o', str(out / (src.stem + '.olean'))]
snapshot = D / f'compile-{i:02d}.source'; snapshot.write_bytes(src.read_bytes())
t = time.monotonic(); p = subprocess.run(cmd, cwd=cfg['cwd'], env=env, capture_output=True, text=True)
log = p.stdout + p.stderr; (D / f'compile-{i:02d}.log').write_text(log)
row = dict(status='DEVELOPMENT_ONLY_NOT_FINAL_VERIFICATION', command=cmd, source_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),
    exit_code=p.returncode, diagnostics=log, seconds=time.monotonic()-t,
    environment=dict(LEAN_PATH=env['LEAN_PATH'], cwd=cfg['cwd']), root2_peer_receipt_required_for_final_gate=True)
(D / f'compile-{i:02d}.json').write_text(json.dumps(row,indent=2)+'\n')
progress = dict(status='in_progress',milestone='development_whole_source_pass' if p.returncode==0 else 'development_type_errors_being_resolved',
    model='gpt-6.1-sol',model_reasoning_effort='max',write_scope='resume-015 only',development_only=True,
    original_poincare_complete=False,development_attempt=i,exit_code=p.returncode,source_sha256=row['source_sha256'],
    development_object=str(out/(src.stem+'.olean')) if p.returncode==0 else None,
    prerequisite_status='root2 independent/root acceptance required before final verification',updated_utc=datetime.now(timezone.utc).isoformat())
for n in ['PROGRESS.json','progress.json']: (R/n).write_text(json.dumps(progress,indent=2)+'\n')
print('attempt',i,'exit',p.returncode); print(log)
sys.exit(p.returncode)
