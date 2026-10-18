#!/usr/bin/env python3
"""Independent complete-source gate. All writes stay below this review directory.

Every invocation creates a new attempt; failed invocations remain intact.
Five original targets and the recursively discovered 24 research prerequisites
are compiled from their originals, with no author research object path.
Library/toolchain objects are reused read-only and recursively inventoried.
"""
from pathlib import Path
import collections, datetime, hashlib, json, os, re, subprocess, sys, time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
AUTHOR = HERE.with_name('puncture_smoothing_foundation')
ROOT = HERE.parents[2]
TARGETS = ['TangentMicrobundle', 'MicrobundleGerms', 'ActualPunctureTangent',
           'SmoothingDependency', 'ActualSmoothingConsumer']
stamp = datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
EV = HERE / 'evidence' / ('attempt-' + stamp)
OBJ = EV / 'objects'
OBJ.mkdir(parents=True)
def save(n, v):
    (EV / n).write_text(json.dumps(v, indent=2, ensure_ascii=False) + '\n')
def sha(p):
    h = hashlib.sha256()
    with p.open('rb') as f:
        for chunk in iter(lambda: f.read(8*1024*1024), b''):
            h.update(chunk)
    return h.hexdigest()
def rel(p):
    return str(p.relative_to(ROOT)) if p.is_relative_to(ROOT) else str(p)
def clean(s):
    out = []; i = depth = 0; string = False
    while i < len(s):
        if depth:
            if s.startswith('/-', i): depth += 1; i += 2
            elif s.startswith('-/', i): depth -= 1; i += 2
            else:
                if s[i] == '\n': out.append('\n')
                i += 1
        elif string:
            out.append(s[i])
            if s[i] == '\\' and i+1 < len(s): out.append(s[i+1]); i += 2; continue
            if s[i] == '"': string = False
            i += 1
        elif s.startswith('/-', i): depth = 1; i += 2
        elif s.startswith('--', i):
            j = s.find('\n', i); i = len(s) if j == -1 else j
        else:
            if s[i] == '"': string = True
            out.append(s[i]); i += 1
    assert depth == 0
    return ''.join(out)
def imports(p):
    out = []; prelude = False
    for raw in clean(p.read_text()).splitlines():
        s = raw.strip()
        if not s or s == 'module': continue
        if s == 'prelude': prelude = True; continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', s)
        if not m: break
        out.extend(m[1].split())
    if not prelude and 'Init' not in out: out.insert(0, 'Init')
    return out

try:
    cfg = json.loads((AUTHOR / 'environment.json').read_text())
    TOOL = Path(cfg['tool']).resolve()
    assert TOOL == ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
    base = [Path(p) for p in cfg['LEAN_PATH'].split(os.pathsep)
            if Path(p).resolve() != (AUTHOR / 'objects').resolve()]
    assert all(not p.is_relative_to(ROOT / 'research') for p in base)
    search = [AUTHOR] + list(map(Path, cfg['source_search_paths']))
    resolved = {}; headers = {}; order = []; visiting = set()
    def visit(n):
        if n in resolved: return
        assert n not in visiting, ('cyclic header', n)
        visiting.add(n)
        f = Path(*n.split('.')).with_suffix('.lean')
        p = next((b/f for b in search if (b/f).is_file()), None)
        assert p, ('missing source', n)
        hs = imports(p); headers[n] = hs
        for dep in hs: visit(dep)
        visiting.remove(n); resolved[n] = p.resolve(); order.append(n)
    for n in TARGETS + ['Lean.Util.CollectAxioms', 'Lean.Compiler.ImplementedByAttr']: visit(n)
    research = [n for n in order if resolved[n].is_relative_to(ROOT / 'research') and n not in TARGETS]
    assert len(research) == 24, research
    plan = json.loads((AUTHOR / 'evidence/dependency-plan.json').read_text())
    assert {n: str(resolved[n]) for n in research} == {r['module']:r['source'] for r in plan}
    fresh = research + TARGETS
    author_manifest = json.loads((AUTHOR/'evidence/manifest.json').read_text())
    original_matches = {}
    for rec in author_manifest['new_module_builds']:
        p = Path(rec['source'])
        if p.stem in TARGETS:
            assert sha(p) == rec['source_sha256']
            original_matches[p.stem] = dict(source=rel(p), sha256=sha(p), matches_author_source_record=True)
    for rec in author_manifest['research_dependency_builds']:
        p = Path(rec['source']); snapshot = Path(rec['snapshot'])
        assert sha(p) == sha(snapshot) == rec['source_sha256']
        original_matches[rec['module']] = dict(source=rel(p), snapshot=rel(snapshot), sha256=sha(p), matches_author_source_record=True)
    assert set(original_matches) == set(fresh)
    save('unchanged-original-sources.json',original_matches)
    assert all(not (b / Path(*n.split('.')).with_suffix('.olean')).exists() for b in base for n in fresh)
    scan = {}
    for n in fresh:
        code = clean(resolved[n].read_text())
        bad = [m.group() for m in re.finditer(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', code)]
        scan[n] = dict(source=rel(resolved[n]), forbidden_tokens=bad)
        assert not bad, (n, bad)
    save('source-integrity-scan.json', scan)
    save('resolved-headers.json', {n:dict(source=rel(p), imports=headers[n]) for n,p in sorted(resolved.items())})
    save('fresh-build-order.json', [dict(module=n, source=rel(resolved[n]), category='target' if n in TARGETS else 'research-prerequisite') for n in fresh])
    selected = {}; tracked = set(resolved.values())
    for n,p in sorted(resolved.items()):
        if n in fresh: continue
        f = Path(*n.split('.')).with_suffix('.olean')
        logical = next((b/f for b in base if (b/f).is_file()), None)
        assert logical, ('missing reused object', n)
        physical = logical.resolve()
        artifacts = {physical}
        for pat in [physical.name + '.*', physical.stem + '.ir*', physical.stem + '.ilean']:
            artifacts.update(a.resolve() for a in physical.parent.glob(pat) if a.is_file())
        tracked.update(artifacts)
        selected[n] = dict(source=rel(p), source_sha256=sha(p), selected_path=rel(logical),
                           physical_path=rel(physical), object_sha256=sha(physical),
                           artifacts={rel(a):sha(a) for a in sorted(artifacts)},
                           provenance='read-only pinned library/toolchain cache; not freshly rebuilt')
    save('reused-library-provenance.json', selected)
    probe = EV / 'IndependentAudit.lean'
    probe.write_text('''import ActualSmoothingConsumer
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let selected : Array Name := #[NAMES]
  liftIO <| IO.println ("MODULESJSON\\t" ++ (toJson (env.header.moduleNames.map Name.toString)).compress)
  let mut count := 0
  for (name, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx.toNat]!
      if selected.contains mod then
        let axioms ← collectAxioms name
        let bad := axioms.filter fun a => a != `propext && a != `Classical.choice && a != `Quot.sound
        unless bad.isEmpty do throwError "disallowed axioms: {name}: {bad}"
        if ci.isUnsafe || ci.isPartial then throwError "unsafe/partial declaration: {name}"
        if (Compiler.getImplementedBy? env name).isSome then throwError "implemented_by: {name}"
        let kind := match ci with
          | .axiomInfo _ => "axiom"
          | .defnInfo _ => "definition"
          | .thmInfo _ => "theorem"
          | .opaqueInfo _ => "opaque"
          | .quotInfo _ => "quotient"
          | .inductInfo _ => "inductive"
          | .ctorInfo _ => "constructor"
          | .recInfo _ => "recursor"
        if kind == "axiom" then throwError "new axiom: {name}"
        let ty ← liftTermElabM <| Meta.ppExpr ci.type
        let row := Json.mkObj [("module", toJson mod.toString), ("name", toJson name.toString),
          ("kind", toJson kind), ("internal", toJson name.isInternalDetail),
          ("private", toJson (isPrivateName name)), ("unsafe", toJson ci.isUnsafe),
          ("partial", toJson ci.isPartial), ("implemented_by", Json.null),
          ("axioms", toJson (axioms.map Name.toString)), ("type", toJson ty.pretty)]
        liftIO <| IO.println ("AUDITJSON\\t" ++ row.compress)
        count := count + 1
  liftIO <| IO.println s!"COUNT\\t{count}"
'''.replace('NAMES', ', '.join('`'+n for n in fresh)))
    semantic = EV / 'EndpointProbe.lean'
    semantic.write_text('''import ActualSmoothingConsumer
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
set_option format.width 160
#check @PunctureSmoothing.Microbundle
#check @PunctureSmoothing.Microbundle.GermEquiv
#check @PunctureSmoothing.actualPunctureTangent
#check @PunctureSmoothing.actualPuncture_noncompact
#check @PunctureSmoothing.exists_actual_puncture_smoothing_of_microbundle_inputs
#check @PunctureSmoothing.poincare_of_actual_tangent_inputs_and_bare_proper_product
#print PunctureSmoothing.Microbundle.IsTrivial
#print PunctureSmoothing.actualPunctureTangent
#print PunctureSmoothing.actualPunctureTangent_eq_for_any_atlas
#print PunctureSmoothing.actualPuncture_chartAt
#print PunctureSmoothing.actualPuncture_noncompact
#print PunctureSmoothing.exists_actual_puncture_smoothing_of_microbundle_inputs
#print PunctureSmoothing.poincare_of_actual_tangent_inputs_and_bare_proper_product
#print Poincare4D.contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4
#print Poincare4D.secondCountableTopology_of_homotopyEquiv_sphere4
#check @Poincare4D.ProperRecognition.exists_proper_homotopy_equivalence_puncture
#check @Poincare4D.ActualProductConsumer.poincare_of_actual_smoothing_and_bare_proper_product
open Set Topology TopologicalSpace Poincare4D PunctureSmoothing
open scoped ContinuousMap Manifold ContDiff
example {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) : Nonempty ({p}ᶜ : Set M) := by
  let : ContractibleSpace ({p}ᶜ : Set M) := contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4 h p
  infer_instance
example : (tangentMicrobundle (E := Euclidean4) (M := Euclidean4)).IsTrivial :=
  euclidean4_tangent_isTrivial
example : ∃ c : ChartedSpace Euclidean4 Euclidean4,
    letI : ChartedSpace Euclidean4 Euclidean4 := c
    IsManifold (𝓘(ℝ, Euclidean4)) ∞ Euclidean4 := ⟨inferInstance, inferInstance⟩
''')
    env = os.environ.copy()
    for k in ['LEAN_SYSROOT','LEAN_SRC_PATH','LEAN_OPTS']: env.pop(k, None)
    env['LEAN_PATH'] = os.pathsep.join(map(str, [OBJ] + base))
    env['PATH'] = str(TOOL.parent) + os.pathsep + env['PATH']
    save('environment.json', dict(tool=str(TOOL), LEAN_PATH=env['LEAN_PATH'], source_search_paths=list(map(str,search)),
          author_object_paths_excluded=True, other_research_caches_excluded=True,
          source_roots=[str(resolved[n].parent) for n in fresh], python_executable=sys.executable,
          removed_environment_keys=['LEAN_SYSROOT','LEAN_SRC_PATH','LEAN_OPTS']))
    configs = {AUTHOR / n for n in ['STATUS.md','SOURCE_CONTRACT.md','LIBRARY_INVENTORY.md','environment.json','build_dependencies.py','verify.py','evidence/manifest.json','evidence/dependency-plan.json']}
    configs.update({Path(__file__).resolve(), probe, semantic, EV/'environment.json', EV/'source-integrity-scan.json', EV/'fresh-build-order.json', EV/'resolved-headers.json', EV/'reused-library-provenance.json', EV/'unchanged-original-sources.json', ROOT/'AGENTS.md'})
    configs.update(Path(r['snapshot']) for r in author_manifest['research_dependency_builds'])
    for d in [ROOT/'stable435/formal', ROOT/'stable435/differential-geometry'] + list((ROOT/'stable435/formal/.lake/packages').iterdir()):
        for n in ['lakefile.lean','lakefile.toml','lake-manifest.json','lean-toolchain']:
            if (d/n).is_file(): configs.add((d/n).resolve())
    configs.update((AUTHOR/'sources').glob('*'))
    configs.update(ROOT/'research/sources'/n for n in ['freedman1982.pdf','freedman1982.txt'])
    configs.update({ROOT/'research/toolchain435stable/latest-verification.json'})
    # Lean executable, shipped dynamic runtime and the Python interpreter used by the gate.
    binaries = {TOOL, Path(sys.executable).resolve()}
    binaries.update(p.resolve() for p in TOOL.parent.parent.rglob('*.dylib') if p.is_file())
    tracked.update(p.resolve() for p in configs | binaries if p.is_file())
    def hashes(): return {rel(p):sha(p) for p in sorted(tracked)}
    before = hashes(); save('hashes-before.json', before)
    versions = dict(lean=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),
       mathlib=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT/'stable435/formal/.lake/packages/mathlib',text=True).strip(),
       differential_geometry=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT/'stable435/differential-geometry',text=True).strip(),
       dylibs=[rel(p) for p in sorted(binaries) if p.suffix=='.dylib'])
    assert 'version 4.35.0' in versions['lean'] and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in versions['lean']
    assert versions['mathlib'] == '56a005855ea17e0b0958f73ec801ae140b0a1679'
    save('versions.json', versions)
    print('closure',len(resolved),'reused',len(selected),'fresh research',len(research),'hashes',len(before), flush=True)
    runs=[]; fresh_hashes={}
    def run(p, name, out=None):
        cmd=[str(TOOL),'--root='+str(p.parent),str(p)] + (['-o',str(out)] if out else [])
        start=time.monotonic(); r=subprocess.run(cmd,cwd=HERE,env=env,capture_output=True,text=True)
        log=r.stdout+r.stderr; (EV/(name+'.log')).write_text(log)
        row=dict(stage=name, command=cmd, exit_code=r.returncode, warnings=log.count('warning:'),
                 diagnostic_bytes=len(log.encode()), seconds=round(time.monotonic()-start,3), log_sha256=sha(EV/(name+'.log')))
        if out and r.returncode==0: row['object_sha256']=sha(out)
        runs.append(row); save('runs.json',runs); print(name,r.returncode,len(log.encode()),flush=True)
        assert r.returncode==0 and row['warnings']==0,(name,'see full retained log: '+str(EV/(name+'.log')))
        if out: assert log=='', (name,log)
        return log
    # Each module is compiled completely, unchanged, directly from its original path.
    for n in fresh:
        out=OBJ/Path(*n.split('.')).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
        assert not out.exists()
        run(resolved[n],n,out)
        artifacts={p for p in out.parent.glob(out.name+'*') if p.is_file()}
        artifacts.update(p for p in out.parent.glob(out.stem+'.ir*') if p.is_file())
        fresh_hashes[n] = {rel(p):sha(p) for p in sorted(artifacts)}
        save('fresh-object-hashes-before-consumers.json',fresh_hashes)
    audit=run(probe,'IndependentAudit')
    rows=[json.loads(line.split('\t',1)[1]) for line in audit.splitlines() if line.startswith('AUDITJSON\t')]
    actual_modules=json.loads(next(line.split('\t',1)[1] for line in audit.splitlines() if line.startswith('MODULESJSON\t')))
    save('compiled-declarations.json', sorted(rows,key=lambda row:(row['module'],row['name'])))
    save('actual-loader-module-names.json',actual_modules)
    assert set(actual_modules)==set(resolved),dict(missing=set(resolved)-set(actual_modules), extra=set(actual_modules)-set(resolved))
    counts=collections.Counter(row['module'] for row in rows)
    assert len(rows)==319 and sum(counts[n] for n in TARGETS)==96 and sum(counts[n] for n in research)==223, counts
    assert len({r['name'] for r in rows})==len(rows)
    run(semantic,'EndpointProbe')
    after=hashes();save('hashes-after.json',after)
    fresh_after={n:{p:sha(ROOT/p) for p in paths} for n,paths in fresh_hashes.items()}
    save('fresh-object-hashes-after-consumers.json',fresh_after)
    assert before==after, 'tracked input changed'
    assert fresh_hashes==fresh_after, 'fresh object changed while consumed'
    result=dict(pass_gate=True, independent_review=True, target_count=5, fresh_research_count=24,
        reused_library_object_count=len(selected), recursive_module_count=len(resolved), tracked_input_count=len(before),
        module_counts=dict(counts), target_declarations=96, dependency_declarations=223,
        private_count=sum(r['private'] for r in rows if r['module'] in TARGETS),
        internal_count=sum(r['internal'] for r in rows if r['module'] in TARGETS),
        allowed_axioms=['propext','Classical.choice','Quot.sound'], all_inputs_unchanged=True,
        all_fresh_objects_unchanged=True, no_author_research_objects=True,
        smoothing_discharged=False, original_endpoint_unconditional=False,
        recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
    save('verification.json',result)
    (HERE/'LATEST_ATTEMPT').write_text(str(EV.relative_to(HERE))+'\n')
    print('PASS', json.dumps(result), flush=True)
except BaseException as e:
    if 'before' in globals():
        after_failure=hashes(); save('hashes-after-failure.json',after_failure)
        save('failure-integrity.json',dict(inputs_unchanged=before==after_failure))
    save('failure.json',dict(error=repr(e), recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat()))
    raise
