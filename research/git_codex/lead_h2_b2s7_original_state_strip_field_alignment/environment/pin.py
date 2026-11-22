from datetime import datetime
from pathlib import Path
import hashlib
import json
import subprocess

root = Path(__file__).resolve().parent.parent
repo = root.parents[2]
integ = repo.parent / 'integration'
lower = Path('/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h2_b2s7_original_lower_lyapunov_piece')

def load(p):
    return json.loads(p.read_text())

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def write(p,data):
    p.write_text(json.dumps(data,indent=2)+'\n')

cfg=load(lower/'environment/environment.json')
search=[root/'objects',lower/'objects']+[Path(p) for p in cfg['LEAN_PATH'].split(':') if Path(p)!=lower/'objects']
cfg['LEAN_PATH']=':'.join(map(str,search))
write(root/'environment/environment.json',cfg)
manifest=load(lower/'environment/ORIGINAL-BINDINGS.json')
for p in (lower/'environment/environment.json',lower/'environment/ORIGINAL-BINDINGS.json'):
    manifest['author_environments'].append(dict(path=str(p),sha256=sha(p)))
for mod in ('B2SLowerPieceOrbit','B2SLowerPieceRates','B2SLowerPieceCutoff',
            'B2SLowerLyapunovPiece','B2SLowerLyapunovConsumer','B2SLowerCentralAscent','B2SLowerRegularAscent'):
    src=lower/'source'/f'{mod}.lean'
    obj=lower/'objects'/f'{mod}.olean'
    rel=Path('research/git_codex')/lower.name/'source'/src.name
    assert src.read_bytes()==subprocess.check_output(['git','-C',str(integ),'show',f'20261e6692:{rel}'])
    assert [p/obj.name for p in search if (p/obj.name).is_file()]==[obj]
    for rec in sorted((lower/'build').glob(f'{mod}-*.json'),reverse=True):
        r=load(rec)
        if r['exit_code']==0 and r['source_sha256']==sha(src) and r['olean_sha256']==sha(obj):
            break
    else:
        raise ValueError(f'Missing successful official receipt for {mod}')
    assert not r.get('probe',False) and r['watchdog_kill'] is None
    snap=Path(r['source_snapshot'])
    assert sha(snap)==r['source_sha256_after']==sha(src) and sha(Path(r['log_path']))==r['log_sha256']
    assert r['command'][:5]==[cfg['lean'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','-M','8192']
    assert 0<r['elapsed_seconds']<=240 and 0<r['peak_rss_kb']<=8*1024*1024
    manifest['bindings'].append(dict(module=mod,source=str(src),source_sha256=sha(src),
        source_snapshot=str(snap),source_snapshot_sha256=sha(snap),receipt=str(rec),receipt_sha256=sha(rec),
        olean=str(obj),resolved_olean=str(obj.resolve()),olean_sha256=sha(obj),commit='20261e6692',
        commit_path=str(rel)))
write(root/'environment/ORIGINAL-BINDINGS.json',manifest)
