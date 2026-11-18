from datetime import datetime
from pathlib import Path
import hashlib
import json
import subprocess

root = Path(__file__).resolve().parent.parent
repo = root.parents[2]
integ = repo.parent / 'integration'
ascent = Path('/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h2_b2s7_original_common_height_ascent')
central_receipts = Path('/Users/zeng/Lean4D-worktrees/integration/research/git_codex/lead_h2_b2s7_original_central_lyapunov_gap')
central = repo.parent / 'codex-b7-smooth-collar/research/git_codex' / central_receipts.name
height = central.parent / 'lead_h2_b2s7_original_height_mixed_inverse'
reference = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Crossing/CrossFieldBand.lean')
reference_rev = 'fd2f07fba4c6c102ba626c59153ad98da8f0d442'

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def load(p):
    return json.loads(p.read_text())

def write(p, v):
    p.write_text(json.dumps(v, indent=2) + '\n')

def git_show(repo, rev, path):
    return subprocess.check_output(['git','-C',str(repo),'show',f'{rev}:{path}'])

cfg = load(ascent / 'environment/environment.json')
search = [p/'objects' for p in (root, central, height)] + [
    Path(p) for p in cfg['LEAN_PATH'].split(':') if Path(p) != ascent/'objects'] + [ascent/'objects']
cfg['LEAN_PATH'] = ':'.join(map(str, search))
write(root / 'environment/environment.json', cfg)
manifest = load(ascent / 'environment/ORIGINAL-BINDINGS.json')
central_pin = central_receipts / 'environment/supplier-bindings.json'
for p in (ascent/'environment/environment.json', ascent/'environment/ORIGINAL-BINDINGS.json',
          central_receipts/'environment/environment.json', central_pin):
    manifest['author_environments'].append(dict(path=str(p),sha256=sha(p)))

def bind(module, source, obj, receipt, rev, rel):
    s = sha(source)
    assert git_show(integ, rev, rel) == source.read_bytes()
    r = load(receipt)
    assert not r.get('probe',False) and r['exit_code']==0 and r['watchdog_kill'] is None
    assert r['command'][:5] == [cfg['lean'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','-M','8192']
    assert r['source_sha256'] == r['source_sha256_after'] == s
    snap = Path(r['source_snapshot'])
    assert sha(snap) == s and sha(Path(r['log_path'])) == r['log_sha256']
    assert r['olean_sha256'] == sha(obj) == sha(Path(r['olean_path']))
    elapsed = (datetime.fromisoformat(r['finished_at'])-datetime.fromisoformat(r['started_at'])).total_seconds()
    assert 0 < elapsed <= 240 and 0 < r['peak_rss_kb'] <= 8*1024*1024
    relative = Path(*module.split('.')).with_suffix('.olean')
    assert [p/relative for p in search if (p/relative).is_file()] == [obj]
    manifest['bindings'].append(dict(module=module,source=str(source),source_sha256=s,
        source_snapshot=str(snap),source_snapshot_sha256=sha(snap),receipt=str(receipt),
        receipt_sha256=sha(receipt),olean=str(obj),resolved_olean=str(obj.resolve()),olean_sha256=sha(obj),
        commit=rev,commit_path=str(rel)))

for scope, rev, names in [
    (ascent,'35a2c695e5',('B2SOriginalCommonHeightAscent','B2SOriginalAscentKernel',
        'B2SOriginalAscentRates','B2SReferenceTransverseAscent')),
    (central,'450d8d226a',('B2SCentralLyapunovTarget','B2SCentralLyapunovRates','B2SCentralLyapunovRoom',
        'B2SCentralLyapunov'))]:
    for module in names:
        src=scope/'source'/f'{module}.lean'
        obj=scope/'objects'/f'{module}.olean'
        rel=Path('research/git_codex')/scope.name/'source'/src.name
        for p in sorted((scope/'build').glob(f'{module}-*.json'),reverse=True):
            r=load(p)
            if r['exit_code']==0 and r['source_sha256']==sha(src) and r['olean_sha256']==sha(obj):
                bind(module,src,obj,p,rev,rel)
                break
        else:
            raise ValueError(f'Missing official receipt for {module}')

for row in load(central_pin)['suppliers']:
    if row['module'].startswith('B2SHeightMixed'):
        bind(row['module'], Path(row['source']), Path(row['selected_object']), Path(row['receipt']),
             row['commit'], row['commit_path'])
    elif row['module']=='Mathlib.Analysis.Calculus.ContDiff.Deriv':
        src = Path(row['source'])
        obj = Path(row['selected_object'])
        rel = Path(*row['module'].split('.')).with_suffix('.olean')
        assert git_show(src.parents[4],row['commit'],rel.with_suffix('.lean'))==src.read_bytes()
        assert sha(src)==row['source_sha256'] and sha(obj)==row['olean_sha256']==sha(Path(row['baseline_cache']))
        assert [p/rel for p in search if (p/rel).is_file()]==[obj]
        manifest['shared_mathlib_bindings'].append(dict(module=row['module'],source=str(src),
            source_sha256=sha(src),olean=str(obj),olean_sha256=sha(obj)))

relative = reference.relative_to(reference.parents[5])
assert git_show(reference.parents[5], reference_rev, relative) == reference.read_bytes()
manifest['lower_piece_reference'] = dict(path=str(reference),sha256=sha(reference),
    commit=reference_rev,commit_path=str(relative))
write(root/'environment/ORIGINAL-BINDINGS.json',manifest)
