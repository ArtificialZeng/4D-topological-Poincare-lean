from datetime import datetime
from pathlib import Path
import hashlib
import json
import subprocess

root = Path(__file__).resolve().parent.parent
repo = root.parents[2]
integ = repo.parent / 'integration'
patch = root.parent / 'lead_h2_b2s7_original_common_calibrated_patch'
mixed = repo.parent / 'codex-b7-smooth-collar/research/git_codex/lead_h2_b2s7_original_mixed_projection_derivative'
axial = integ / 'research/git_codex/lead_h2_b2s7_original_lower_axial_control'
span = integ / 'research/git_codex/lead_h2_b2s7_original_mixed_transverse_span'
recenter = integ / 'research/git_codex/lead_h2_b2s7_original_recenter_plaques'
stable = integ / 'research/git_codex/lead_h2_b2s7_original_stable_morse_axes'
cross = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Crossing/CrossFieldBand.lean').parent
dg = cross.parents[4]
dg_rev = 'fd2f07fba4c6c102ba626c59153ad98da8f0d442'

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def load(p):
    return json.loads(p.read_text())

def write(p,v):
    p.write_text(json.dumps(v,indent=2)+'\n')

def git_show(gitdir, rev, path):
    return subprocess.check_output(['git','-C',str(gitdir),'show',f'{rev}:{path}'])

cfg=load(patch/'environment/environment.json')
search=[root/'objects']+[p/'objects' for p in (span,recenter,stable,mixed,axial)]+[Path(x) for x in cfg['LEAN_PATH'].split(':')]
cfg['LEAN_PATH']=':'.join(map(str,search))
write(root/'environment/environment.json',cfg)
mf=load(patch/'environment/ORIGINAL-BINDINGS.json')
for p in (patch/'environment/environment.json',patch/'environment/ORIGINAL-BINDINGS.json',
          mixed/'environment/environment.json',mixed/'environment/supplier-bindings.json',
          span/'environment/environment.json',span/'environment/supplier-bindings.json'):
    mf['author_environments'].append(dict(path=str(p),sha256=sha(p)))

groups=[
    (patch,'5f1069d71c',['B2SCommonCalibrated'+x for x in ('Room','Axis','Rates','Comparison')]),
    (mixed,'c80431ab45',['B2SOriginalMixed'+x for x in ('Target','Flow','Lift','Chain','Rank','Span')]),
    (axial,'cb923d09c360b9385076e1ac4553ad4d85e4171b',['B2SOriginalLowerAxial'+x for x in ('Locus','Direction','Rate')]),
    (span,'b0453afb8d',['B2SOriginalMixedActualSpan','B2SOriginalRecenterMixedDifferentials',
      'B2SOriginalRecenterMixedGerms']),
    (recenter,'88aa3eadf5',['B2SOriginalRecenter'+x for x in ('Plaques','Trajectories','Derivative','Kernel','Transverse')]),
    (stable,'243fc87eb0',['B2SOriginalStablePlaqueReads','B2SOriginalStablePlaqueAdmissions',
        'B2SOriginalLowerStableAxis','B2SOriginalUpperStableAxis'])]
for scope,rev,mods in groups:
    for module in mods:
        src=scope/'source'/f'{module}.lean'
        obj=scope/'objects'/f'{module}.olean'
        rel=Path('research/git_codex')/scope.name/'source'/src.name
        assert git_show(integ,rev,rel)==src.read_bytes()
        assert [p / obj.name for p in search if (p / obj.name).is_file()]==[obj],module
        for receipt in sorted((scope/'build').glob(f'{module}-*.json'),reverse=True):
            r=load(receipt)
            if r['exit_code']==0 and r['source_sha256']==sha(src) and r['olean_sha256']==sha(obj):
                break
        else:
            raise ValueError(f'Missing official receipt for {module}')
        snap=Path(r['source_snapshot'])
        assert snap.read_bytes()==src.read_bytes() and r['source_sha256_after']==sha(src)
        assert not r.get('probe',False) and r['watchdog_kill'] is None
        assert r['command'][:5]==[cfg['lean'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','-M','8192']
        assert Path(r['olean_path']).resolve()==obj.resolve()
        assert sha(Path(r['log_path']))==r['log_sha256']
        elapsed=(datetime.fromisoformat(r['finished_at'])-datetime.fromisoformat(r['started_at'])).total_seconds()
        assert 0<elapsed<=240 and 0<r['peak_rss_kb']<=8*1024*1024
        mf['bindings'].append(dict(module=module,source=str(src),source_sha256=sha(src),
            source_snapshot=str(snap),source_snapshot_sha256=sha(snap),receipt=str(receipt),
            receipt_sha256=sha(receipt),olean=str(obj),resolved_olean=str(obj.resolve()),olean_sha256=sha(obj),
            commit=rev,commit_path=str(rel)))
mf['ascent_reference']=[]
for name in ('CrossFieldBand','TransverseAscent'):
    upstream=cross/f'{name}.lean'
    path=upstream.relative_to(dg)
    assert git_show(dg,dg_rev,path)==upstream.read_bytes()
    item=dict(source=str(upstream),sha256=sha(upstream),commit=dg_rev,commit_path=str(path))
    if name=='TransverseAscent':
        local=root/'source/B2SReferenceTransverseAscent.lean'
        source=upstream.read_text()
        statement="∃ w : E, fderiv ℝ N y w = 0 ∧"
        result="  refine ⟨w, hwN, ?_, ?_⟩"
        assert source.count(statement)==source.count(result)==1
        source=source.replace(statement,statement+"\n          fderiv ℝ a y w = a y ∧ fderiv ℝ b y w = -b y ∧")
        source=source.replace(result,"  refine ⟨w, hwN, hwa, hwb, ?_, ?_⟩")
        local.write_text(source)
        item['local_sha256']=sha(local)
        item['local_source']=str(local)
    mf['ascent_reference'].append(item)
write(root/'environment/ORIGINAL-BINDINGS.json',mf)
