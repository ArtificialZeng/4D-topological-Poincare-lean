from pathlib import Path
import hashlib
import json
import subprocess

root = Path(__file__).resolve().parent.parent
repo = root.parents[2]
prior = root.parent / 'lead_h2_b2s7_original_upper_transverse_potential'
author_repo = repo.parent / 'codex-b7-smooth-collar'
integ = repo.parent / 'integration'
lower = author_repo / 'research/git_codex/lead_h2_b2s7_original_lower_model_tube'
base = '8e7500dab3e77481d5ad07388641a2706227a7d3'
lower_commit = 'f82e31e8d1'
prefix = author_repo / 'research/git_codex'
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):
    return json.loads(p.read_text())
def write(p, v):
    p.write_text(json.dumps(v, indent=2) + '\n')
def committed_source(repo, commit, source, checkout):
    return subprocess.check_output(['git','-C',str(repo),'show',f'{commit}:{source.relative_to(checkout)}'])

manifest = read(prior/'environment/ORIGINAL-BINDINGS.json')
cfg = read(prior/'environment/environment.json')
lower_scopes = [lower] + [prefix / ('lead_h2_b2s7_' + s) for s in (
    'original_lower_normal_potential','original_crossing_escape','protected_collar_obstruction',
    'original_two_chart_localization','original_swept_clearance')]
extra = [p/'objects' for p in lower_scopes]
overlay = root/'supplier-objects'
overlay.mkdir(exist_ok=True)
algebra = prior/'objects/B2SUpperTransverseModel.olean'
link = overlay/algebra.name
if not link.is_symlink():
    link.symlink_to(algebra)
assert link.resolve()==algebra.resolve()
search = [root/'objects'] + extra + [overlay] + [
    Path(x) for x in cfg['LEAN_PATH'].split(':') if Path(x) != prior/'objects']
cfg['LEAN_PATH'] = ':'.join(map(str,search))
write(root/'environment/environment.json',cfg)
for f in (prior/'environment/environment.json', prior/'environment/ORIGINAL-BINDINGS.json',
          lower/'environment/environment.json', lower/'environment/supplier-bindings.json'):
    manifest['author_environments'].append(dict(path=str(f),sha256=sha(f)))

def bind(scope, name, commit_repo=None, commit=None, checkout=None, exposed=True):
    src = scope/'source'/f'{name}.lean'
    obj = scope/'objects'/f'{name}.olean'
    hits = [p/f'{name}.olean' for p in search if (p/f'{name}.olean').is_file()]
    if exposed:
        assert len(hits)==1 and hits[0].resolve()==obj.resolve(), name
    else:
        assert not hits, name
    rs=sorted((scope/'build').glob(f'{name}-*.json'),reverse=True)
    for r in rs:
        d=read(r)
        if d['exit_code']==0 and d['source_sha256']==sha(src):
            break
    else:
        raise ValueError(f'No successful source-bound receipt for {name}')
    assert d['command'][0]==cfg['lean'] and str(src) in d['command']
    assert d['command'][-1]==str(obj)
    assert d.get('olean_sha256',sha(obj))==sha(obj)
    if commit_repo:
        assert src.read_bytes()==committed_source(commit_repo,commit,src,checkout)
    entry=dict(module=name,source=str(src),source_sha256=sha(src),olean=str(obj),
            resolved_olean=str(obj.resolve()),olean_sha256=sha(obj),receipt=str(r),receipt_sha256=sha(r))
    if 'source_snapshot' in d:
        snap=Path(d['source_snapshot'])
        if not snap.is_absolute():
            snap=scope/snap
        assert sha(snap)==sha(src)
        entry.update(source_snapshot=str(snap),source_snapshot_sha256=sha(snap))
    if exposed:
        entry['olean'] = str(hits[0])
        manifest['bindings'].append(entry)
    return entry

bind(prior,'B2SUpperTransverseModel',repo,base,repo)
manifest['renamed_upper'] = []
for original, local in [('B2SOriginalUpperRay','B2SProfileUpperRay'),
                        ('B2SOriginalUpperPotential','B2SProfileUpperPotential')]:
    entry = bind(prior,original,repo,base,repo,exposed=False)
    src = Path(entry['source'])
    local_path = root/'source'/f'{local}.lean'
    local_path.write_text(src.read_text()
        .replace('import B2SOriginalUpperRay','import B2SProfileUpperRay')
        .replace('crossing_height_strictAnti','upper_crossing_height_strictAnti'))
    entry.update(local_module=local,local_source=str(local_path),local_source_sha256=sha(local_path))
    manifest['renamed_upper'].append(entry)
    for f in (src, Path(entry['receipt']), Path(entry['resolved_olean']), local_path):
        manifest['author_environments'].append(dict(path=str(f),sha256=sha(f)))
for scope,names in [
    (lower,('B2SLowerModelLift','B2SOriginalLowerModelCoordinates','B2SOriginalLowerModelLift',
            'B2SOriginalLowerModelOverlap','B2SOriginalLowerModelSection','B2SOriginalLowerModelTube')),
    (lower_scopes[1],('B2SLowerPotentialTarget','B2SLowerTail','B2SLowerPotential','B2SLowerPotentialConsumer')),
    (lower_scopes[2],('B2SCrossingEscapeTarget','B2SCrossingEscape','B2SCrossingEscapeConsumer','B2SCrossingNoReturn')),
    (lower_scopes[3],('B2SFixedCollarTarget','B2SCollarCrossingOrbit')),
    (lower_scopes[4],('B2STwoChartTarget','B2STwoChartScalar','B2STwoChartFlow','B2STwoChartLocalization')),
    (lower_scopes[5],('B2SSweptClearanceTarget','B2SSweptClearance','B2SSweptCalibration','B2SSweptCalibrationConsumer'))]:
    for name in names:
        if scope==lower:
            bind(scope,name,integ,lower_commit,author_repo)
        else:
            bind(scope,name)
ref = Path(manifest['euclidean_port']['source'])
dg = ref.parents[5]
cut = ref.parents[1]/'Setup/CancelModel.lean'
assert cut.read_bytes()==committed_source(dg,manifest['euclidean_port']['commit'],cut,dg)
manifest['author_environments'].append(dict(path=str(cut),sha256=sha(cut)))
write(root/'environment/ORIGINAL-BINDINGS.json',manifest)
