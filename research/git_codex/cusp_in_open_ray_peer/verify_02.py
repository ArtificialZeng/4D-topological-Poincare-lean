"""Independent CX010 whole-source gate over only the frozen nonauthor cusp bank."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time, traceback

W = Path(__file__).resolve().parent
A = W.parent / 'cusp_in_open_ray'
P = W.parent / 'radial_cusp_producer_peer'
E = W / 'gate_02'
O = E / 'objects'
N = 'CuspInOpenRay'
S = W / 'sources' / (N + '.lean')
B = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
T = B / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
assert not E.exists(), 'Preserve each formal attempt'
E.mkdir(); O.mkdir(); (E / 'logs').mkdir()
save = lambda n, v: (E / n).write_text(json.dumps(v, indent=2) + '\n')
controls = {}; runs = []

def pin(p, expected=None):
    p = Path(p).resolve(strict=True)
    if str(p) in controls:
        assert expected is None or expected == controls[str(p)], ('conflicting pin', str(p))
        return
    h = sha(p)
    assert expected is None or expected == h, ('input drift', str(p), expected, h)
    controls[str(p)] = h

base = {k: v for k, v in os.environ.items() if k in {
    'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
base['PYTHONDONTWRITEBYTECODE'] = '1'

def run(label, source, env, out=None):
    cmd = [str(T), '-DautoImplicit=false', '-DmaxHeartbeats=4000000']
    cmd += ['--root=' + str(W / 'sources'), str(source), '-o', str(out), '-i', str(out.with_suffix('.ilean'))] if out else ['--stdin']
    start = time.monotonic()
    r = subprocess.run(cmd, cwd=W, env=env, input=None if out else source.read_text(), text=True, capture_output=True, timeout=300)
    txt = r.stdout + r.stderr
    log = E / 'logs' / (label + '.log'); log.write_text(txt)
    row = {'label': label, 'argv': cmd, 'exit_code': r.returncode,
           'seconds': time.monotonic() - start, 'source_sha256': sha(source),
           'object_sha256': sha(out) if out and out.exists() else None,
           'log': str(log), 'log_sha256': sha(log), 'output_bytes': len(txt.encode()),
           'warning_headers': len(re.findall(r'\bwarning:', txt))}
    runs.append(row); save('runs.json', runs)
    print(label, r.returncode, len(txt.encode()), round(row['seconds'], 2), flush=True)
    assert r.returncode == 0 and not re.search(r'\berror:|sorryAx|declaration uses .sorry.', txt), txt[-16000:]
    return txt

try:
    pin(A / 'FINAL_FREEZE.json', '907bde912607b1351a5d4465823b942490332994e2c746c3c33858754470ffed')
    af = read(A / 'FINAL_FREEZE.json')
    for rel, row in af['files'].items(): pin(A / rel, row['sha256'])
    pin(P / 'FINAL_REVIEW_FREEZE.json', '20622b284c27066152c207dcfa9da9101920af5aa1b1c5132935e4875bf5eb8d')
    pf = read(P / 'FINAL_REVIEW_FREEZE.json')
    for rel, row in pf['files'].items(): pin(P / rel, row['sha256'])
    ph = read(P / 'evidence/hashes-before.json')
    assert ph == read(P / 'evidence/hashes-after.json')
    bank = read(P / 'evidence/actual-source-object-pairs.json')
    assert len(bank) == 4852 and N not in bank
    old_actual = read(P / 'evidence/actual-loader.json')
    assert set(old_actual) == set(bank)
    pairs = {}; families = {}; selected_bindings = {}
    for m, r in bank.items():
        obj = Path(r['physical_object']).resolve(strict=True)
        src = Path(r['source']).resolve(strict=True)
        selected = P / 'evidence/objects' / Path(*m.split('.')).with_suffix('.olean')
        assert old_actual[m] == str(selected)
        assert selected.resolve(strict=True) == obj
        assert '/deepseek/' not in str(obj) and '/development/' not in str(obj)
        pin(src, r['source_sha256']); pin(obj, r['object_sha256'])
        fam = []
        for suffix in ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig', '.ilean']:
            p = obj.with_suffix(suffix)
            if not p.is_file(): continue
            expected = r['object_sha256'] if suffix == '.olean' else ph.get(str(p))
            if expected is None and p.is_relative_to(P):
                expected = pf['files'][str(p.relative_to(P))]['sha256']
            assert expected is not None, ('unbound native companion', m, str(p))
            q = selected.with_suffix(suffix)
            assert q.resolve(strict=True) == p
            pin(p, expected); families[str(p)] = expected; selected_bindings[str(q)] = str(p)
            fam.append({'selected': str(q), 'physical': str(p), 'sha256': expected})
        pairs[m] = {'source': str(src), 'source_sha256': r['source_sha256'],
                    'selected_object': str(selected), 'physical_object': str(obj),
                    'object_sha256': r['object_sha256'], 'family': fam,
                    'prior_ledger': str(P / 'evidence/actual-source-object-pairs.json'),
                    'accepted_old_not_rebuilt_or_newly_semantically_reviewed': True}
    assert all(not m.startswith(('DifferentialGeometry.', 'PoincareLib.', 'Poincare4D.')) for m in bank)
    for suffix in ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig', '.ilean']:
        assert not (O / (N + suffix)).exists()
        assert not (P / 'evidence/objects' / (N + suffix)).exists()
    pin(T, 'd1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf')
    pin(S, '624e4b63ea745520f3e75ec4df9909d8e2f5ec562e408c6398b04dda47586ab3')
    assert S.read_bytes() == (A / (N + '.lean')).read_bytes()
    version = subprocess.check_output([str(T), '--version'], text=True, env=base).strip()
    assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
    env = dict(base, LEAN_PATH=str(O) + os.pathsep + str(P / 'evidence/objects'))
    priorenv = dict(base, LEAN_PATH=str(P / 'evidence/objects'))
    prior = E / 'PriorLoader.input'
    prior.write_text('import RadialCuspProducer\nimport Mathlib.Topology.MetricSpace.HausdorffDistance\nimport Lean\nopen Lean Elab Command in\nrun_cmd do\n for m in (← getEnv).header.moduleNames do\n  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"\n')
    reader = E / 'AllOwned.input'
    reader.write_text('''import CuspInOpenRay
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 let mut stored : Array Name := #[]
 let mut indexed : Array Name := #[]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for idx in [:env.header.moduleNames.size] do
  if env.header.moduleNames[idx]! == `CuspInOpenRay then
   for ci in env.header.moduleData[idx]!.constants do
    let n := ci.name
    stored := stored.push n
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected safety {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
 for (n, _) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   if env.header.moduleNames[i.toNat]! == `CuspInOpenRay then
    indexed := indexed.push n
 unless stored.size == indexed.size && stored.all indexed.contains do
  throwError "Native stored/indexed declaration coverage mismatch"
 liftIO <| IO.println s!"COVERAGE\\t{stored.size}\\t{indexed.size}"
#print CuspInOpenRay.width
#print CuspInOpenRay.G
#print CuspInOpenRay.G_properties
#print axioms CuspInOpenRay.G_properties
#check CuspInOpenRay.positive_halfspace_calibration
example (V : Set (ℝ × EuclideanSpace ℝ (Fin 3))) (hV : IsOpen V)
    (h0 : (0, 0) ∉ V) (hray : ∀ t, 3/4 ≤ t → (t, 0) ∈ V) :
    Topology.IsOpenEmbedding
      (RadialCuspProducer.cusp (E := EuclideanSpace ℝ (Fin 3)) (3/4) (1/(4*Real.exp 1)) (CuspInOpenRay.width (3/4) V)) ∧
    IsProperMap (fun x : {x : ℝ × EuclideanSpace ℝ (Fin 3) // 0 ≤ x.1} =>
      RadialCuspProducer.cusp (E := EuclideanSpace ℝ (Fin 3)) (3/4) (1/(4*Real.exp 1)) (CuspInOpenRay.width (3/4) V) x.1) ∧
    Set.range (RadialCuspProducer.cusp (E := EuclideanSpace ℝ (Fin 3)) (3/4) (1/(4*Real.exp 1))
      (CuspInOpenRay.width (3/4) V)) ⊆ V ∧
    RadialCuspProducer.cusp (E := EuclideanSpace ℝ (Fin 3)) (3/4) (1/(4*Real.exp 1))
      (CuspInOpenRay.width (3/4) V) (1, 0) = (1, 0) :=
  CuspInOpenRay.G_properties V hV h0 hray
''')
    save('environment.json', {'tool': str(T), 'tool_sha256': sha(T), 'tool_version': version,
         'LEAN_PATH': env['LEAN_PATH'], 'fresh_whole_sources': [N], 'initially_empty_target_output': True,
         'exact_old_peer': str(P), 'old_peer_final_sha256': sha(P / 'FINAL_REVIEW_FREEZE.json'),
         'old_bank_source_main_pairs': len(bank), 'new_reference_builds': 0,
         'author_target_dependency': False, 'DS006_or_development_fallback': False,
         'prior_cusp_author_role_disclosed': True})
    save('inherited-source-object-pairs.json', pairs)
    save('native-family-bindings.json', families)
    save('old-selected-bindings.json', selected_bindings)
    save('source-order.json', [N])
    for p in [Path(__file__), W/'SOURCE_FREEZE.json', W/'PREPARATION.md', W/'PREPARATION_INPUTS.json',
              prior, reader, E/'environment.json', E/'inherited-source-object-pairs.json',
              E/'native-family-bindings.json', E/'old-selected-bindings.json', E/'source-order.json']:
        pin(p)
    save('hashes-before.json', controls)
    discovery = run('pinned-old-loader', prior, priorenv)
    loaded = {}
    for line in discovery.splitlines():
        assert line.startswith('LOAD\t'), line
        _, m, path = line.split('\t'); assert m not in loaded; loaded[m] = path
    assert loaded == old_actual
    text = run('fresh-complete-CuspInOpenRay', S, env, O/(N+'.olean'))
    assert text == '', 'Record any unexpected source diagnostics'
    audit = run('native-all-owned-literal-formula-consumer', reader, env)
    actual = {}; decl = []; coverage = None
    for line in audit.splitlines():
        if line.startswith('LOAD\t'):
            _, m, path = line.split('\t'); assert m not in actual; actual[m] = path
        elif line.startswith('DECL\t'):
            _, n, internal, private, axioms = line.split('\t')
            decl.append({'name': n, 'internal': internal == 'true', 'private': private == 'true', 'axioms': axioms})
        elif line.startswith('COVERAGE\t'):
            _, stored, indexed = line.split('\t'); coverage = {'stored': int(stored), 'indexed': int(indexed)}
    assert set(actual) == set(bank) | {N}
    assert actual[N] == str(O / (N + '.olean')) and not Path(actual[N]).is_symlink()
    assert len(decl) == len({d['name'] for d in decl}) == coverage['stored'] == coverage['indexed']
    assert any(d['name'] == 'CuspInOpenRay.G_properties' for d in decl)
    for m, r in pairs.items():
        assert actual[m] == r['selected_object']
        assert str(Path(actual[m]).resolve(strict=True)) == r['physical_object']
    for selected, physical in selected_bindings.items():
        assert str(Path(selected).resolve(strict=True)) == physical
    after = {p: sha(p) for p in controls}; save('hashes-after.json', after)
    assert after == controls
    save('actual-loader.json', actual); save('all-owned.json', decl); save('coverage.json', coverage)
    obj = O / (N + '.olean')
    fp = {N: {'source': str(S), 'source_sha256': sha(S), 'selected_object': str(obj),
              'physical_object': str(obj), 'object_sha256': sha(obj),
              'role': 'INDEPENDENT_FRESH_COMPLETE_SOURCE',
              'family': {str(p): sha(p) for p in O.glob(N + '.*') if p.is_file() and not p.is_symlink()}}}
    save('fresh-source-object-pairs.json', fp)
    save('actual-source-object-pairs.json', pairs | fp)
    author_obj = read(A / 'evidence/fresh-source-object-pairs.json')[N]['object_sha256']
    v = {'status': 'INDEPENDENT_CX010_SEMANTIC_AND_FRESH_KERNEL_PASS',
         'at': datetime.now(timezone.utc).isoformat(), 'source_sha256': sha(S),
         'source_lines': len(S.read_text().splitlines()), 'target_object_sha256': sha(obj),
         'object_matches_author': sha(obj) == author_obj, 'fresh_whole_sources': 1,
         'new_reference_builds': 0, 'all_owned': len(decl),
         'public': sum(not d['internal'] and not d['private'] for d in decl),
         'internal_including_private': sum(d['internal'] for d in decl),
         'private': sum(d['private'] for d in decl), 'native_stored_indexed_sets_equal': True,
         'all_private_generated_included': True, 'standard_three_transitive_axioms_only': True,
         'strict_safety': True, 'actual_loader': len(actual), 'old_actual_loader': len(bank),
         'controlled_hashes': len(controls), 'native_family_files_bound': len(families),
         'before_after_hashes_equal': True, 'selected_old_paths_fixed': True,
         'source_zero_diagnostics': True, 'author_target_fallback': False,
         'DS006_or_development_fallback': False, 'literal_formula_E3_consumer_compiled': True,
         'actual_nonvacuous_positive_halfspace_calibration_compiled_in_full_source': True,
         'prior_cusp_author_review_not_claimed_independent': True,
         'root_integration_or_Claude_acceptance_claimed': False,
         'global_original_center_family_or_S2_claimed': False, 'runs': runs}
    save('verification.json', v)
    print(json.dumps(v, indent=2), flush=True)
except BaseException as ex:
    save('failure.json', {'status': 'FAILURE_PRESERVED', 'exception': repr(ex), 'traceback': traceback.format_exc()})
    raise
