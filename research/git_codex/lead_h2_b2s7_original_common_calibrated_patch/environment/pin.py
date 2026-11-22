from pathlib import Path
import hashlib
import json
import subprocess

root = Path(__file__).resolve().parent.parent
repo = root.parents[2]
integ = repo.parent / 'integration'
profile = root.parent / 'lead_h2_b2s7_original_calibrated_upper_profile'
common = repo.parent / 'codex-b7-smooth-collar/research/git_codex/lead_h2_b2s7_original_common_regular_tube'

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def read(p):
    return json.loads(p.read_text())

def write(p, v):
    p.write_text(json.dumps(v, indent=2) + '\n')

cfg = read(profile / 'environment/environment.json')
search = [root/'objects', common/'objects'] + [Path(p) for p in cfg['LEAN_PATH'].split(':')]
cfg['LEAN_PATH'] = ':'.join(map(str,search))
write(root / 'environment/environment.json', cfg)
manifest = read(profile / 'environment/ORIGINAL-BINDINGS.json')
for p in (profile/'environment/environment.json', profile/'environment/ORIGINAL-BINDINGS.json',
          common/'environment/environment.json', common/'environment/supplier-bindings.json'):
    manifest['author_environments'].append(dict(path=str(p), sha256=sha(p)))

for scope, rev, modules in [
    (profile,'2319addec',('B2SUpperProfileScalar','B2SProfileUpperRay','B2SProfileUpperPotential',
       'B2SProfileLowerAxis','B2SOriginalUpperProfile','B2SProfileCalibration','B2SProfileSectionBounds')),
    (common,'ec0709f9f9',('B2SCommonRegularTarget','B2SCommonRegularOrbit','B2SCommonRegularTube',
       'B2SCommonRegularRead','B2SCommonRegularField','B2SCommonRegularCutoff','B2SCommonRegularBlend'))]:
    for module in modules:
        src = scope/'source'/f'{module}.lean'
        obj = scope/'objects'/f'{module}.olean'
        tracked = Path('research/git_codex') / scope.name / 'source' / src.name
        assert subprocess.check_output(['git','-C',str(integ),'show',f'{rev}:{tracked}']) == src.read_bytes()
        hits = [p / obj.name for p in search if (p/obj.name).is_file()]
        assert hits == [obj], module
        for r in sorted((scope/'build').glob(f'{module}-*.json'),reverse=True):
            rec=read(r)
            if rec['exit_code']==0 and rec['source_sha256']==sha(src):
                break
        else:
            raise ValueError(f'No successful receipt for {module}')
        snap = Path(rec['source_snapshot'])
        assert snap.read_bytes() == src.read_bytes()
        assert rec['command'][0] == cfg['lean'] and str(src) in rec['command'] and rec['command'][-1] == str(obj)
        assert rec['olean_sha256'] == sha(obj)
        manifest['bindings'].append(dict(module=module,source=str(src),source_sha256=sha(src),
            source_snapshot=str(snap),source_snapshot_sha256=sha(snap),receipt=str(r),receipt_sha256=sha(r),
            olean=str(obj),resolved_olean=str(obj.resolve()),olean_sha256=sha(obj)))
write(root / 'environment/ORIGINAL-BINDINGS.json', manifest)
