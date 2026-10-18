"""Validate completed fresh runs after correcting a stale reference-loader assertion.

All four sources, umbrella and kernel axiom audit already exited zero. The
original checker incorrectly required an unchanged, cached CoveringAtlas to
come from the fresh overlay. No Lean sources changed and no runs are invented.
"""
from pathlib import Path
import datetime, hashlib, json, subprocess
EV=Path(__file__).resolve().parent; W=EV.parent; ROOT=W.parents[2]
OBJ=EV/'fresh-objects'; FORMAL=ROOT/'stable435/formal'
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
save=lambda n,v: (EV/n).write_text(json.dumps(v,indent=2)+'\n')
P=json.loads((EV/'promotion.json').read_text())
old=json.loads((EV/'old-canonical-hashes.json').read_text())
runs=json.loads((EV/'runs.json').read_text())
assert len(runs)==6 and all(r['exit_code']==0 for r in runs)
assert all(r['diagnostic_bytes']==0 for r in runs[:-1])
tracked={str(ROOT/p):h for p,h in old.items()}
for x in P['sources']:
    for k in ['original','promoted']: tracked[str(ROOT/x[k])]=x[k+'_sha256']
tracked[str(FORMAL/'Poincare4D.lean')]=P['umbrella_sha256']
assert all(sha(Path(p))==h for p,h in tracked.items())
mods={x['module'] for x in P['sources']};decl=[];loaded={};axs=set()
log=(EV/'all-canonical-declarations.log').read_text()
assert 'error:' not in log and 'warning:' not in log
for l in log.splitlines():
    if l.startswith('LOAD\t'):
        _,m,path=l.split('\t');loaded[m]=path
        if m in mods or m=='Poincare4D':
            target=OBJ/Path(*m.split('.')).with_suffix('.olean')
            assert Path(path)==target and target.is_file() and not target.is_symlink()
    if l.startswith('DECL\t'):
        _,m,n,i,pr,a=l.split('\t');aa=[x.strip() for x in a.strip('[]').split(',') if x.strip()]
        assert set(aa)<={'propext','Classical.choice','Quot.sound'};axs.update(aa)
        decl.append(dict(module=m,name=n,internal=i=='true',private=pr=='true',axioms=aa))
assert mods<=set(loaded)
assert len([m for m in loaded if m.startswith('Poincare4D.')])==583
assert Path(loaded['DifferentialGeometry.Topology.Manifold.CoveringAtlas']).resolve()==(
    ROOT/'stable435/differential-geometry/.lake/build/lib/lean/DifferentialGeometry/Topology/Manifold/CoveringAtlas.olean').resolve()
new=[d for d in decl if d['module'] in mods]
save('actual-loader.json',loaded);save('compiled-declarations.json',decl);save('tracked-source-hashes.json',tracked)
C=json.loads((W/'environment.json').read_text())
save('verification.json',dict(recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    fresh_sources=5,promoted_sources=4,canonical_modules=583,all_canonical_constants=len(decl),
    new_constants=len(new),new_public_constants=sum(not(d['private'] or d['internal']) for d in new),
    axioms=sorted(axs),sources_unchanged=True,actual_loader_modules=len(loaded),
    toolchain=subprocess.check_output([C['tool'],'--version'],text=True).strip(),runs=runs,
    scope='Four complete promoted sources and umbrella fresh; every compiled canonical declaration audited including private/generated; old native/reference/canonical prerequisites reused.',
    checker_correction='All Lean runs passed. Original postprocessor had an obsolete fresh-CoveringAtlas assertion copied from previous integration. Corrected loader check validates its actual unchanged reference-cache path; no Lean source changes or invented rerun.',
    **{'pass':True}))
print('FINAL PASS',len(decl),'new',len(new))
