"""Fresh all108 promoted sources+umbrella; all canonical native declarations.

Three accepted reference compatibility modules retain their original identities.
All prior artifacts are linked read-only. This does not rebuild the old library.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time, traceback

EV = Path(__file__).resolve().parent; W = EV.parent; ROOT = W.parents[3]
FORMAL = ROOT/'stable435/formal'; OBJ = EV/'fresh-objects'
assert not OBJ.exists(); OBJ.mkdir()
P = json.loads((EV/'promotion.json').read_text())
BASE = ROOT/'research/parallel_codex/casson_finite_standard_pair_peer_review/evidence-independent-fresh4-r3/objects'
NATIVE = FORMAL/'.lake/build/lib/lean'
REF = ROOT/'stable435/differential-geometry/.lake/build/lib/lean'
CONFIG = json.loads((ROOT/'research/parallel_codex/microbundle_relative_lift/integration/environment.json').read_text())
TOOL = CONFIG['tool']
mods = {s['module']:ROOT/s['promoted'] for s in P['sources']}
compat = P['compatibility_prerequisites']
old = json.loads((EV/'old-canonical-hashes.json').read_text())
inputs = json.loads((EV/'research-input-hashes.json').read_text())
oldmods = {str(Path(p).relative_to('stable435/formal').with_suffix('')).replace('/', '.') for p in old}
assert len(mods) == 108 and len(oldmods) == 583 and len(compat) == 3
env = os.environ.copy(); env.pop('LEAN_SYSROOT',None); env.pop('LEAN_SRC_PATH',None)
native_paths = CONFIG['LEAN_PATH'].split(':')[1:]
assert all('/research/' not in p for p in native_paths)
env['LEAN_PATH'] = ':'.join([str(OBJ)]+native_paths)

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def save(n,v): (EV/n).write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
links = {}; runs = []; tracked = {}
def link(q,p,kind):
    assert p.is_file(),str(p)
    q.parent.mkdir(parents=True,exist_ok=True)
    if q.is_symlink(): q.unlink()
    assert not q.exists(),str(q)
    q.symlink_to(p.resolve()); links[str(q)] = dict(target=str(p.resolve()),kind=kind)
def family(p):
    return sorted(set([p]+list(p.parent.glob(p.name+'.*'))+
                      list(p.parent.glob(p.stem+'.ir*'))+list(p.parent.glob(p.stem+'.ilean'))))
def run(stage,p,out=None):
    cmd=[TOOL,'-DautoImplicit=false','-DmaxHeartbeats=8000000',
         '--root='+str(FORMAL if out else EV),str(p)]
    if out: out.parent.mkdir(parents=True,exist_ok=True); cmd+=['-o',str(out)]
    st=time.monotonic(); r=subprocess.run(cmd,cwd=FORMAL,env=env,capture_output=True,text=True)
    log=r.stdout+r.stderr; (EV/(stage+'.log')).write_text(log)
    runs.append(dict(stage=stage,command=cmd,exit_code=r.returncode,
                     diagnostic_bytes=len(log.encode()),seconds=time.monotonic()-st))
    save('runs.json',runs); print(stage,r.returncode,len(log.encode()),flush=True)
    assert r.returncode==0,log
    if out: assert log=='',log
    return log
lc='''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''

try:
    # Populate a complete read-only reference namespace, then override it with
    # the accepted finite-pair closure (including the three original-name ports).
    for prefix,kind in [(REF/'DifferentialGeometry','native-reference-cache'),
                        (BASE/'DifferentialGeometry','accepted-peer-reference-cache')]:
        for p in sorted(prefix.rglob('*')):
            if p.is_file(): link(OBJ/'DifferentialGeometry'/p.relative_to(prefix),p,kind)
    for p0 in sorted(old):
        rel=Path(p0).relative_to('stable435/formal').with_suffix('.olean')
        p=NATIVE/rel
        for a in family(p): link((OBJ/rel).parent/a.name,a,'old-canonical-cache')
    if (NATIVE/'PoincareLib').is_dir():
        for p in sorted((NATIVE/'PoincareLib').rglob('*')):
            if p.is_file(): link(OBJ/'PoincareLib'/p.relative_to(NATIVE/'PoincareLib'),p,'old-PoincareLib-cache')
    assert all(not (OBJ/Path(*m.split('.')).with_suffix('.olean')).exists() for m in mods)
    # No original short research module is an available fallback.
    research_names = {s['original_module'] for s in P['sources']}
    for m in research_names:
        for prefix in [OBJ]+[Path(x) for x in native_paths]:
            assert not (prefix/(m+'.olean')).exists(),('short research fallback',prefix,m)
    save('readonly-overlay.json',links)
    save('environment.json',dict(tool=TOOL,cwd=str(FORMAL),LEAN_PATH=env['LEAN_PATH'],
        old_canonical_cache_modules=len(oldmods),fresh_promoted_sources=len(mods),
        compatibility_modules=list(compat),research_module_fallback=False,
        scope='108 complete canonical promoted sources+umbrella fresh. Old583 canonical/native/library artifacts read-only.3 accepted compatibility modules preserve original reference identities and are not fresh rebuilt.'))
    # Lock every old source and research input before any compilation.
    tracked.update({str(ROOT/p):h for p,h in old.items()})
    tracked.update({str(ROOT/p):h for p,h in inputs.items()})
    for x in P['sources']: tracked[str(ROOT/x['promoted'])]=x['promoted_sha256']
    tracked[str(FORMAL/'Poincare4D.lean')]=P['umbrella_sha256']
    for p in [Path(__file__).resolve(),EV/'promote.py',EV/'promotion.json',EV/'dependency-order.json',
              EV/'environment.json',W/'canonical-promotion-plan.json']:
        tracked[str(p)]=sha(p)
    assert all(sha(Path(p))==h for p,h in tracked.items())
    # Include actual old objects needed by old canonical imports AND by all three
    # accepted original-name compatibility prerequisites; no old source rebuild.
    b=EV/'PriorLoader.lean'
    b.write_text('import Poincare4D\n'+''.join('import '+m+'\n' for m in compat)+lc)
    # The main umbrella now imports the new terminal, so use its pre-promotion
    # imports here instead of compiling/loading an unavailable new target.
    b.write_text((EV/'umbrella-before.lean').read_text()+''.join('import '+m+'\n' for m in compat)+lc)
    priorlog=run('prior-loader',b)
    prior={l.split('\t')[1]:l.split('\t')[2] for l in priorlog.splitlines() if l.startswith('LOAD\t')}
    assert all(m not in prior for m in mods)
    for m in compat:
        q=OBJ/Path(*m.split('.')).with_suffix('.olean')
        assert Path(prior[m]).resolve()==q.resolve()
        assert q.resolve()==(BASE/Path(*m.split('.')).with_suffix('.olean')).resolve()
    prior_records=[]
    for m,p0 in prior.items():
        p=Path(p0); prior_records.append(dict(module=m,selected_path=str(p),resolved_path=str(p.resolve()),sha256=sha(p)))
        for a in family(p):
            if a.is_file(): tracked[str(a.resolve())]=sha(a)
    # New modules may add cached reference imports; freeze their entire selected
    # accepted namespace and native package search roots through the accepted
    # terminal loader, rather than guessing dependencies from titles.
    accepted=json.loads((W/'target-geometry-independent/actual-loader.json').read_text())
    for m,p0 in accepted.items():
        if m in research_names: continue
        p=Path(p0)
        if m.startswith('Poincare4D.'):
            # The fresh root supplies current canonical objects above; old
            # research overlay aliases are not selected by this gate.
            q=OBJ/Path(*m.split('.')).with_suffix('.olean')
            if q.exists(): p=q
        for a in family(p):
            if a.is_file(): tracked[str(a.resolve())]=sha(a)
    before={p:sha(Path(p)) for p in sorted(tracked)}
    assert all(before[p]==h for p,h in tracked.items())
    save('hashes-before.json',before);save('prior-loader.json',prior_records)
    for x in P['sources']:
        m=x['module']; run(x['original_module'],ROOT/x['promoted'],OBJ/Path(*m.split('.')).with_suffix('.olean'))
    run('Poincare4D',FORMAL/'Poincare4D.lean',OBJ/'Poincare4D.olean')
    a=EV/'AllCanonicalDeclarations.lean'
    # Explicitly import all old canonical modules as well as the real umbrella;
    # the statement is therefore an all-canonical census, even for an old leaf.
    a.write_text('import Poincare4D\n'+''.join('import '+m+'\n' for m in sorted(oldmods))+lc+'''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n,_) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if m.toString.startsWith "Poincare4D." then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{ax.toList}"
''')
    log=run('all-canonical-declarations',a);assert 'warning:' not in log
    loaded={l.split('\t')[1]:l.split('\t')[2] for l in log.splitlines() if l.startswith('LOAD\t')}
    for m in mods:
        assert Path(loaded[m]).resolve()==(OBJ/Path(*m.split('.')).with_suffix('.olean')).resolve()
    assert set(mods)|oldmods <= set(loaded)
    assert Path(loaded['Poincare4D'])==OBJ/'Poincare4D.olean'
    assert not research_names.intersection(loaded)
    for m in compat: assert Path(loaded[m]).resolve()==(BASE/Path(*m.split('.')).with_suffix('.olean')).resolve()
    decl=[]
    for l in log.splitlines():
        if l.startswith('DECL\t'):
            _,m,n,i,pr,ax=l.split('\t')
            decl.append(dict(module=m,name=n,internal=i=='true',private=pr=='true',
              axioms=[x.strip() for x in ax.strip('[]').split(',') if x.strip()]))
    assert all(any(d['module']==m for d in decl) for m in mods)
    after={p:sha(Path(p)) for p in before};assert before==after
    assert all(Path(p).is_symlink() and str(Path(p).resolve())==d['target'] for p,d in links.items())
    save('hashes-after.json',after);save('actual-loader.json',loaded);save('compiled-declarations.json',decl)
    new=[d for d in decl if d['module'] in mods]
    save('fresh-object-hashes.json',{m:sha(OBJ/Path(*m.split('.')).with_suffix('.olean')) for m in list(mods)+['Poincare4D']})
    v=dict(**{'pass':True},recorded_utc=datetime.now(timezone.utc).isoformat(),phase='fresh-canonical-and-axioms-complete;defaultLake-pending',
       promoted_sources=len(mods),fresh_whole_sources=len(mods)+1,compatibility_prerequisites_reused_not_rebuilt=list(compat),
       old_canonical_sources=len(oldmods),all_canonical_modules=len(set(mods)|oldmods),all_canonical_constants=len(decl),
       new_constants=len(new),new_public_constants=sum(not(d['internal'] or d['private']) for d in new),
       axioms=sorted({ax for d in decl for ax in d['axioms']}),all_whole_sources_zero_diagnostics=True,
       all_original_and_promoted_sources_unchanged=True,actual_loader_modules=len(loaded),frozen_selected_files=len(before),
       actual_new_module_loader_paths_checked=True,old_target_fallback_excluded=True,old_library_rebuilt=False,
       scope='108 new canonical proof bodies import-only;3 compatibility module identities retained as old accepted prerequisites;109fresh whole builds and all691canonical module declarations private/generated/public. No original Poincare/DET/product completion claimed.',runs=runs)
    save('verification.json',v);print('FRESH FINAL PASS',len(mods),len(decl),len(new),len(loaded),flush=True)
except Exception:
    save('verification.json',dict(**{'pass':False},error=traceback.format_exc(),runs=runs,
         recorded_utc=datetime.now(timezone.utc).isoformat()));raise
