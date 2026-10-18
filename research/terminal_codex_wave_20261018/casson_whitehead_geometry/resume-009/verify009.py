from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time, traceback

W=Path(__file__).resolve().parent
ROOT=W.parents[3]
CONFIG=ROOT/'research/parallel_codex/edwards_kirby_periodization/cylinder-strip-development/environment.json'
C=json.loads(CONFIG.read_text())
FORMAL=ROOT/'stable435/formal'
EV=W/'evidence/final'; EV.mkdir(parents=True,exist_ok=True)
OBJ=W/'objects-final'; OBJ.mkdir(exist_ok=True)
MODS=['ClaspBandShear', 'ClaspShearBands', 'ClaspShearAmbient', 'ClaspShearConsumer', 'ClaspPeriodicShear', 'ClaspShearFilling', 'Audit009']
FROZEN=[W.parent/'resume-008/objects-final',W.parent/'resume-007/objects-final',W.parent/'resume-006/objects-final',W.parent/'resume-005/objects-final',W.parent/'resume-004/objects-final',W.parent/'resume-003/objects-final']
BASE=FROZEN+[Path(p) for p in C['LEAN_PATH'].split(':')]
assert Path(C['tool'])==ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
assert Path(C['cwd'])==FORMAL
assert not any(OBJ.iterdir()), 'Fresh own object directory required'
assert all(not (p/(m+'.olean')).exists() for p in BASE for m in MODS)
env=os.environ.copy();env.pop('LEAN_SYSROOT',None);env.pop('LEAN_SRC_PATH',None)
env['LEAN_PATH']=':'.join(map(str,[OBJ]+BASE))
env['PATH']=str(Path(C['tool']).parent)+':'+env.get('PATH','')

def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
    return h.hexdigest()
def save(p,d):p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
def object_record(p):
    p=Path(p)
    with p.open('rb') as f:prefix=f.read(4096)
    d=dict(selected=str(p),resolved=str(p.resolve()),bytes=p.stat().st_size,sha256=sha(p),
           binary_header_prefix_bytes=len(prefix),binary_header_prefix_sha256=hashlib.sha256(prefix).hexdigest())
    d['present_companions']={}
    for q in [Path(str(p)+'.private'),Path(str(p)+'.server'),p.with_suffix('.ir')]:
        if q.exists():d['present_companions'][str(q)]=dict(resolved=str(q.resolve()),bytes=q.stat().st_size,sha256=sha(q))
    return d

def source_record(p):
    text=p.read_text(); lines=text.splitlines(keepends=True)
    last=max([i+1 for i,line in enumerate(lines) if line.strip().startswith(('import ','public import '))] or [0])
    header=''.join(lines[:last]).encode()
    return dict(path=str(p),sha256=sha(p),import_header_lines=last,import_header_sha256=hashlib.sha256(header).hexdigest())

frozen_baseline=json.loads((W/'frozen-before.json').read_text())
frozen={str(W.parent/f):h for f,h in frozen_baseline.items()}
assert all(sha(Path(f))==h for f,h in frozen.items())
reused={}
for n,names in [('003',['SignedClaspCurve','SignedClaspTube','SignedClaspDiagram','SignedClaspConsumer','SignedClaspFraming']),
                ('004',['ClaspSpanningDisk','ClaspFourIntersections','ClaspIntersectionSigns','ClaspAmbientOrientation','ClaspZeroFraming']),
                ('005',['ClaspHomologyProduct','ClaspComplementHomology','ClaspPunctureExcision']),
                ('006',['ReverseClaspDisk','ReverseClaspIntersections','ReverseClaspAssembly','ReverseClaspNormalCoordinates','ReverseClaspLocalHomology','ReverseClaspClassNormalization']),
                ('007',['ReverseClaspLocalization','ReverseClaspTubeHomology','ReverseClaspZeroFraming']),
                ('008',['ClaspRelativeCutBands','ClaspRelativeEndDisks','ClaspOriginalBandCoordinates'])]:
    fw=W.parent/('resume-'+n);old=json.loads((fw/'verification.json').read_text())
    for m in names:
        p=fw/'objects-final'/(m+'.olean'); assert sha(p)==old['object_sha256'][m]
        reused[m]=dict(source=source_record(fw/(m+'.lean')),object=object_record(p),
                       author_verification=str(fw/'verification.json'),author_verification_sha256=sha(fw/'verification.json'),
                       status='frozen read-only prerequisite; no author evidence rewritten')
DIRECT=['Poincare4D.CircleHomologyAction','Poincare4D.StandardDottedComplement','Poincare4D.StandardKirbyReference',
 'Poincare4D.FiniteOuterCoordinates','Poincare4D.FiniteOuterTorusTwist','Poincare4D.FiniteCorrectedOuterMark',
 'Poincare4D.Freedman.Casson.FiniteCancellation.SingleKinkCancellation',
 'DifferentialGeometry.Topology.FundamentalGroup.Product',
 'DifferentialGeometry.Topology.Homology.Relative.DisjointExcision',
 'DifferentialGeometry.Topology.Homology.Relative.Coproduct',
 'DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Integral',
 'DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy',
 'DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Relative',
 'DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeMaps',
 'DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalDerivativeComparison',
 'DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalLinearMaps',
 'DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalCharts',
 'DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeVanishing',
 'DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeHomeomorphism',
 'DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality',
 'Poincare4D.PuncturedNormalWinding',
 'Poincare4D.StandardSliceCut','Poincare4D.StandardSliceCutBall','Poincare4D.CutParentBall',
 'Poincare4D.CutParentCross','Poincare4D.HalfRoofBoundary','Poincare4D.HalfOutsideCollar',
 'Poincare4D.ClosedCrossBoundary','Poincare4D.ActualStandardFold',
 'Poincare4D.DumbbellAmbientStraightening',
 'Poincare4D.Freedman.Casson.FiniteCancellation.CoreExplicitCancellation',
 'Poincare4D.Freedman.Casson.FiniteCancellation.CoreCutNormalization',
 'Poincare4D.Freedman.Casson.FiniteCancellation.FiniteSingleCancellation',
 'DifferentialGeometry.Topology.Attachment.Homeomorph',
 'Poincare4D.CapDomeChart','Poincare4D.RadialBodyBall',
 'Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ParametricRadialCompactification',
 'DifferentialGeometry.Topology.Homeomorph.RadialCompactification',
 'DifferentialGeometry.Topology.Homeomorph.ConjugateFamily',
 'DifferentialGeometry.Topology.Homeomorph.Conjugate',
 'DifferentialGeometry.Topology.Homeomorph.SphereExtension',
 'DifferentialGeometry.Topology.LocalDegree.SphereSuspension.RadialExtension']
for m in DIRECT:
    rel=Path(*m.split('.'))
    srcbase=ROOT/'stable435/differential-geometry' if m.startswith('DifferentialGeometry.') else FORMAL
    src=srcbase/rel.with_suffix('.lean')
    obj=next(p/rel.with_suffix('.olean') for p in BASE if (p/rel.with_suffix('.olean')).is_file())
    reused[m]=dict(source=source_record(src),object=object_record(obj),status='supplied native cache reused read-only; not recompiled here')
READ=[ROOT/'research/terminal_codex_wave_20261018/periodic_lift/resume-008/root-acceptance.json',
 ROOT/'research/terminal_codex_wave_20261018/periodic_lift/resume-009/root-acceptance.json',
 ROOT/'research/terminal_codex_wave_20261018/periodic_lift/resume-010/root-acceptance.json',
 W.parent/'STEERING.md',W/'RESUME.md',W.parent/'TASK.md',W.parent/'DECISION.md',
 ROOT/'research/sources/freedman1982.pdf',
 ROOT/'stable435/formal/Poincare4D/ParentCocore.lean',
 ROOT/'stable435/formal/Poincare4D/GlobalSelfPlumbing.lean',
 ROOT/'stable435/formal/Poincare4D/ExtendedCrossArms.lean',
 ROOT/'stable435/formal/Poincare4D/CutCocoreCoordinates.lean']
tracked=[Path(__file__),W/'build.py',CONFIG,Path(C['tool'])]+READ+[W/(m+'.lean') for m in MODS]+[Path(p) for p in frozen]
tracked += [Path(d['source']['path']) for d in reused.values()]+[Path(d['object']['selected']) for d in reused.values()]
def snapshot():return {str(p):sha(p) for p in sorted(set(tracked))}
before=snapshot();save(EV/'hashes-before.json',before)
save(EV/'frozen-author-artifacts.json',frozen);save(EV/'direct-prerequisites.json',reused)
save(EV/'environment.json',dict(tool=C['tool'],cwd=C['cwd'],LEAN_PATH=env['LEAN_PATH'],own_objects=str(OBJ),
 frozen_prerequisite_prefixes=list(map(str,FROZEN)),base_environment=str(CONFIG),base_environment_sha256=sha(CONFIG),
 cache_scope='Fresh own objects; exact frozen 008 then 007 then 006 then 005 then 004 then 003 objects-final; supplied native path only'))
runs=[]
def run(stage,args):
    t=time.monotonic();p=subprocess.run(args,cwd=C['cwd'],env=env,capture_output=True,text=True)
    log=p.stdout+p.stderr;(EV/(stage+'.log')).write_text(log)
    runs.append(dict(stage=stage,command=args,exit_code=p.returncode,seconds=time.monotonic()-t,diagnostic_bytes=len(log.encode())))
    save(EV/'runs.json',runs);print(stage,p.returncode,len(log.encode()),flush=True)
    assert p.returncode==0,log[-9000:]
    return log
try:
    run('lean-version',[C['tool'],'--version'])
    for m in MODS:
        src=(W/(m+'.lean')).read_text()
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|implemented_by)\b',src),m
        log=run(m,[C['tool'],'--root='+str(W),str(W/(m+'.lean')),'-o',str(OBJ/(m+'.olean'))])
        assert not log,log
    log=run('native-collectAxioms',[C['tool'],'--root='+str(W),'--run',str(W/'Audit009.lean')])
    assert 'warning:' not in log and 'error:' not in log
    loaded={};decls=[]
    for line in log.splitlines():
        if line.startswith('LOAD\t'):
            _,m,p=line.split('\t');loaded[m]=dict(selected=p,resolved=str(Path(p).resolve()))
            assert any(Path(p).is_relative_to(b) for b in [OBJ]+BASE),(m,p)
        elif line.startswith('DECL\t'):
            _,m,n,internal,private,own_axiom,is_unsafe,is_partial,implemented,axioms=line.split('\t')
            decls.append(dict(module=m,name=n,internal=internal=='true',private=private=='true',
                own_axiom=own_axiom=='true',unsafe=is_unsafe=='true',partial=is_partial=='true',implemented_by=implemented=='true',
                axioms=[a.strip() for a in axioms.strip('[]').split(',') if a.strip()]))
        else:raise AssertionError('Unexpected audit output '+line)
    for m in MODS:
        assert Path(loaded[m]['selected'])==OBJ/(m+'.olean')
        assert any(d['module']==m for d in decls),m
    for m,d in reused.items():
        # Frozen orientation/sign modules are intentionally read-only evidence;
        # only actual imported dependencies must occur in this loader.
        if m in loaded:assert loaded[m]['resolved']==d['object']['resolved'],m
    assert any(d['module']=='Audit009' and d['internal'] for d in decls)
    assert any(d['module']=='Audit009' and d['name']=='main' for d in decls)
    allowed={'propext','Classical.choice','Quot.sound'}
    assert all(set(d['axioms'])<=allowed for d in decls)
    assert all(not any(d[k] for k in ['own_axiom','unsafe','partial','implemented_by']) for d in decls)
    save(EV/'actual-loader.json',loaded);save(EV/'compiled-declarations.json',decls)
    print('Hashing actual loaded cache objects and present companions',len(loaded),flush=True)
    cache={m:object_record(d['selected']) for m,d in loaded.items()}
    save(EV/'actual-cache-hashes.json',cache)
    after=snapshot();assert before==after,'Tracked source/prerequisite changed during verification'
    save(EV/'hashes-after.json',after)
    sources={m:source_record(W/(m+'.lean')) for m in MODS};save(EV/'source-import-headers.json',sources)
    srcsha={m+'.lean':d['sha256'] for m,d in sources.items()};save(W/'source-sha256.json',srcsha)
    counts={m:dict(all_compiled=sum(d['module']==m for d in decls),generated_or_private=sum(d['module']==m and (d['internal'] or d['private']) for d in decls)) for m in MODS}
    result=dict(pass_=True,status='author_verified_constructed_ambient_preprocessing_and_original_filling_extension_relative_recognition_pending',
      model='gpt-6-astra',model_reasoning_effort='ultra',frozen_prerequisite_status={'resume003':'root accepted plus peer','resume004':'root accepted bounded scope','resume005':'ROOT_ACCEPTED; independent fresh4/all95 source and object match; receipt recorded', 'resume006':'ROOT_ACCEPTED fresh7/all195; receipt periodic_lift/resume-009', 'resume007':'ROOT_ACCEPTED literal original ZeroFraming both signs; independent fresh4/all88; receipt periodic_lift/resume-010', 'resume008':'author fresh4/all107; independent review assigned; exact frozen author prefix reused, no peer substitution'},exact_target='Actual framed ambient relative recognition of frozen correctedCandidate against parentComparison of original corrected outer mark, with whole extendable generator seam',
      intrinsic_zero_framing_reused_from_frozen007=True,actual_ambient_preprocessing_constructed=True,original_filling_preprocessing_extension_constructed=True,actual_ambient_relative_recognition_proved=False,adjunction_extension_of_recognition_constructed=False,claimed_whitehead_recognition=False,claimed_casson_standardness=False,
      original_poincare_theorem_complete=False,
      closed_consumers=['Poincare4D.ClaspBandShear.cutHomeomorph_targetBand','Poincare4D.ClaspBandShear.cutHomeomorph_generator','Poincare4D.ClaspBandShear.periodicCut_targetBand','Poincare4D.ClaspBandShear.ambient_generator','Poincare4D.ClaspBandShear.ambient_targetBand','Poincare4D.ClaspBandShear.fillingHomeomorph','Poincare4D.ClaspBandShear.originalFilledHomeomorph_parent','Poincare4D.ClaspBandShear.originalFilledHomeomorph_cell'],
      fresh_whole_sources=MODS,module_counts=counts,all_own_compiled_declarations=len(decls),
      allowed_axioms=sorted(allowed),actual_axioms=sorted({a for d in decls for a in d['axioms']}),
      source_sha256=srcsha,object_sha256={m:sha(OBJ/(m+'.olean')) for m in MODS},
      own_targets_resolve_to_fresh_objects=True,whole_source_compile_zero_diagnostics=True,native_collectAxioms_pass=True,
      native_safety_and_implementedBy_checks_pass=True,no_owned_axiom_unsafe_partial_implementedBy=True,
      all_private_generated_and_self_auditor_included=True,actual_loader_modules=len(loaded),
      actual_loaded_olean_and_present_companion_hashes=str(EV/'actual-cache-hashes.json'),
      header_hash_method='Each source prefix through its final import; each loaded .olean first min(4096,size) bytes. Full .olean SHA256 recorded separately. Companion hashes record presence, not a claim each was loaded.',
      frozen_author_artifacts_unchanged=True,scoped_hashes_unchanged=True,
      proof_scope='Constructed compactly supported full target cut-ball shear with full frozen-band image and generator fixed. Constructed endpoint-compatible periodic variant, its actual ambient homeomorphism of the same complement, full band formula, whole generator fixed and actual original filling extension. No source-to-frozen-target retained-torus comparison or framing effect of such a comparison is proved; recognition remains open.',
      cache_scope='Exact frozen prerequisites and supplied native caches reused read-only; canonical and frozen modules not rebuilt or reaudited.',
      evidence_dir=str(EV),runs=runs,recorded_utc=datetime.now(timezone.utc).isoformat())
    assert all(n in {d['name'] for d in decls} for n in result['closed_consumers'])
    result['pass']=result.pop('pass_');save(W/'verification.json',result)
    print('FINAL PASS',counts,flush=True)
except Exception:
    save(W/'verification.json',dict(pass_=False,runs=runs,error=traceback.format_exc(),actual_ambient_relative_recognition_proved=False,original_poincare_theorem_complete=False))
    raise
