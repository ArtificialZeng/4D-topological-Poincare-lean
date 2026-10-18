"""Independent whole-source review: fresh target, accepted old bank read-only."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time, traceback

W = Path(__file__).resolve().parent
A = W.parent / 'puncture_closed_margin_transport'
P = W.parent / 'centered_fresh_reference_gate'
PE = P / 'fresh_gate_02'; PO = PE / 'objects'
E = W / 'evidence'; O = E / 'objects'
N = 'PunctureClosedMargin'; S = W / 'sources' / (N + '.lean')
B = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
T = B / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
assert not E.exists(), 'Preserve every formal attempt'
E.mkdir(); O.mkdir(); (E / 'logs').mkdir()
save = lambda n, v: (E / n).write_text(json.dumps(v, indent=2) + '\n')
controls = {}; runs = []

def pin(p, expected=None):
    p = Path(p).resolve(strict=True)
    if str(p) in controls:
        assert expected is None or controls[str(p)] == expected, ('conflicting pin', p)
        return
    actual = sha(p)
    assert expected is None or actual == expected, ('input drift', str(p), expected, actual)
    controls[str(p)] = actual

def freeze_files(root, name, expected):
    pin(root / name, expected)
    f = read(root / name)
    rows = f['files']
    return {r['path']: r for r in rows} if isinstance(rows, list) else rows

base = {k: v for k, v in os.environ.items() if k in {
    'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
base['PYTHONDONTWRITEBYTECODE'] = '1'

def run(label, source, env, out=None):
    cmd = [str(T), '-DautoImplicit=false', '-DmaxHeartbeats=4000000']
    cmd += ['--root=' + str(W / 'sources'), str(source), '-o', str(out), '-i', str(out.with_suffix('.ilean'))] if out else ['--stdin']
    start = time.monotonic()
    p = subprocess.run(cmd, cwd=W, env=env, input=None if out else source.read_text(),
                       text=True, capture_output=True, timeout=300)
    txt = p.stdout + p.stderr
    log = E / 'logs' / (label + '.log'); log.write_text(txt)
    row = {'label': label, 'argv': cmd, 'exit_code': p.returncode,
           'seconds': time.monotonic() - start, 'source_sha256': sha(source),
           'object_sha256': sha(out) if out and out.exists() else None,
           'log': str(log), 'log_sha256': sha(log), 'output_bytes': len(txt.encode()),
           'warning_headers': len(re.findall(r'\bwarning:', txt)),
           'error_headers': len(re.findall(r'\berror:', txt))}
    runs.append(row); save('runs.json', runs)
    print(label, p.returncode, len(txt.encode()), round(row['seconds'], 2), flush=True)
    assert p.returncode == 0 and not re.search(r'\berror:|sorryAx|declaration uses .sorry.', txt), txt[-16000:]
    return txt

try:
    af = freeze_files(A, 'FINAL_FREEZE.json', 'd123ebd80ddccefd0048c74749cb886b1523609662e2a3094d8deca521a1e34e')
    for rel, row in af.items(): pin(A / rel, row['sha256'])
    assert len(af) == 33
    pf = freeze_files(P, 'FINAL_FREEZE.json', 'f897ab2101b1f2c43da136985982d81af26d8596ae6184c2f66a2462097aa51b')
    root_receipt = Path('/Users/zeng/Lean4D-worktrees/integration/coord/milestones/CX-ORIGINAL-CENTER-INTEGRATION/20261018T160741Z/INTEGRATION_POSTCHECK.json')
    pin(root_receipt)
    assert read(root_receipt)['pass'] is True
    assert read(root_receipt)['peer_final_sha256'] == sha(P / 'FINAL_FREEZE.json')
    for rel in ['verification.json', 'REPORT.md', 'fresh_gate_02/environment.json',
                'fresh_gate_02/verification.json', 'fresh_gate_02/inherited-source-object-pairs.json',
                'fresh_gate_02/fresh-source-object-pairs.json', 'fresh_gate_02/hashes-before.json',
                'fresh_gate_02/hashes-after.json', 'fresh_gate_02/native-family-bindings.json']:
        pin(P / rel, pf[rel]['sha256'])
    bank = read(PE / 'inherited-source-object-pairs.json') | read(PE / 'fresh-source-object-pairs.json')
    assert len(bank) == 6376 and N not in bank
    ph = read(PE / 'hashes-before.json')
    assert ph == read(PE / 'hashes-after.json')
    author_old = read(A / 'evidence/inherited-source-object-pairs.json')
    expected_old_loader = {m: p for m, p in read(A / 'evidence/actual-loader.json').items() if m != N}
    assert set(author_old) == set(expected_old_loader) and len(author_old) == 5592
    pairs = {}; families = {}; aliases = {}; roles = {}
    for m, prior in author_old.items():
        r = bank[m]
        src = Path(r['source']).resolve(strict=True); obj = Path(r['physical_object']).resolve(strict=True)
        selected = PO / Path(*m.split('.')).with_suffix('.olean')
        assert expected_old_loader[m] == str(selected)
        assert selected.resolve(strict=True) == obj
        assert '/development/' not in str(obj) and '/deepseek/' not in str(obj)
        for k in ['source_sha256', 'object_sha256']: assert r[k] == prior[k]
        assert str(src) == prior['source'] and str(obj) == prior['physical_object']
        pin(src, r['source_sha256']); pin(obj, r['object_sha256'])
        rf = r.get('family', {})
        fh = {x['physical']: x['sha256'] for x in rf} if isinstance(rf, list) else rf
        fam = []
        for suffix in ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig', '.ilean']:
            p = obj.with_suffix(suffix)
            if not p.is_file(): continue
            h = r['object_sha256'] if suffix == '.olean' else fh.get(str(p), ph.get(str(p)))
            if h is None and p.is_relative_to(P): h = pf[str(p.relative_to(P))]['sha256']
            assert h is not None, ('unbound native companion', m, p)
            q = selected.with_suffix(suffix)
            assert q.resolve(strict=True) == p
            pin(p, h); families[str(p)] = h; aliases[str(q)] = str(p)
            fam.append({'selected': str(q), 'physical': str(p), 'sha256': h})
        assert fam == prior['family']
        role = r.get('role', r.get('credit', 'PRIOR_FRESH_SOURCE_OBJECT'))
        roles[role] = roles.get(role, 0) + 1
        pairs[m] = {'source': str(src), 'source_sha256': r['source_sha256'],
                    'selected_object': str(selected), 'physical_object': str(obj),
                    'object_sha256': r['object_sha256'], 'family': fam,
                    'inherited_role': role, 'prior_ledger': str(PE),
                    'accepted_old_not_rebuilt_or_newly_reviewed': True}
    assert len(families) == 33526
    overlap_file = W.parent / 'ds006_inherited_rebuild/evidence/fresh-source-object-pairs.json'
    pin(overlap_file)
    overlap = sorted(set(pairs) & set(read(overlap_file)))
    assert overlap == []
    pin(T, 'd1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf')
    pin(S, '90b9ea9f9c5216b1da106e2552ec005dd711610ef1de0302c681554775009ccd')
    assert S.read_bytes() == (A / 'sources' / (N + '.lean')).read_bytes()
    for suffix in ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig', '.ilean']:
        assert not (O / (N + suffix)).exists() and not (PO / (N + suffix)).exists()
    version = subprocess.check_output([str(T), '--version'], env=base, text=True).strip()
    assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
    env = dict(base, LEAN_PATH=str(O) + os.pathsep + str(PO))
    priorenv = dict(base, LEAN_PATH=str(PO))
    prior = E / 'PriorLoader.input'
    prior.write_text(''.join(l + '\n' for l in S.read_text().splitlines() if l.startswith('import ')) + '''import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
    reader = E / 'AllOwned.input'
    reader.write_text('''import PunctureClosedMargin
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
  if env.header.moduleNames[idx]! == `PunctureClosedMargin then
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
   if env.header.moduleNames[i.toNat]! == `PunctureClosedMargin then
    indexed := indexed.push n
 unless stored.size == indexed.size && stored.all indexed.contains do
  throwError "Native stored/indexed coverage mismatch"
 liftIO <| IO.println s!"COVERAGE\\t{stored.size}\\t{indexed.size}"
#check PunctureClosedMargin.closed_margin_embedding
#check PunctureClosedMargin.proper_transfer
#check PunctureClosedMargin.locallyFinite_transfer
#check PunctureClosedMargin.transportRegularRayChart
#check PunctureClosedMargin.transport_family_geometry
#check PunctureClosedMargin.identity_chart_calibration
#check LashofTubeAssembly.AnchoredFlatChartFamily.exists_rayTubeChartFamily_of_regular
#check LashofTubeAssembly.AnchoredFlatChartFamily.RayTubeChartFamily.toAnchoredFlatChartFamily
#print axioms PunctureClosedMargin.transportRegularRayChart
#print axioms PunctureClosedMargin.transport_family_geometry
#print axioms PunctureClosedMargin.identity_chart_calibration
example {M : Type*} [TopologicalSpace M] [T2Space M] {k : ℕ}
 (u : EuclideanSpace ℝ (Fin 4) → M) (hu : Topology.IsOpenEmbedding u) (R : ℝ)
 (r : LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart
   ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) k)
 (hb : ∀ x : ↥(LashofTubeAssembly.HalfSpace k), ‖(r.F x.1 : EuclideanSpace ℝ (Fin 4))‖ ≤ R) :
 IsProperMap (fun x : ↥(LashofTubeAssembly.HalfSpace k) =>
   PunctureClosedMargin.punctureMap u hu (r.F x.1)) :=
 (PunctureClosedMargin.transportRegularRayChart u hu R r hb).properHalf
example {M : Type*} [TopologicalSpace M] [T2Space M]
 (u : EuclideanSpace ℝ (Fin 4) → M) (hu : Topology.IsOpenEmbedding u) (R : ℝ)
 (r : LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart
   ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) 3)
 (hb : ∀ x : ↥(LashofTubeAssembly.HalfSpace 3), ‖(r.F x.1 : EuclideanSpace ℝ (Fin 4))‖ ≤ R) :
 ∃ r' : LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart ({u 0}ᶜ : Set M) 3,
   r'.F = PunctureClosedMargin.punctureMap u hu ∘ r.F ∧
   r'.center = PunctureClosedMargin.punctureMap u hu r.center :=
 ⟨PunctureClosedMargin.transportRegularRayChart u hu R r hb, rfl, rfl⟩
example : Nonempty (LashofTubeAssembly.AnchoredFlatChartFamily PunctureClosedMargin.P0 3 Unit) :=
 ⟨(PunctureClosedMargin.transportRegularRayChart
   (id : PunctureClosedMargin.E4 → PunctureClosedMargin.E4) Topology.IsOpenEmbedding.id 1
   PunctureClosedMargin.identitySeedChart PunctureClosedMargin.identitySeedChart_closed_margin).
   toRayTubeChart.toAnchoredFlatChartFamily⟩
''')
    save('environment.json', {'tool': str(T), 'tool_sha256': sha(T), 'tool_version': version,
         'LEAN_PATH': env['LEAN_PATH'], 'fresh_whole_sources': [N], 'initially_empty_output': True,
         'old_bank': str(PO), 'old_bank_final_sha256': sha(P / 'FINAL_FREEZE.json'),
         'old_selected_modules': len(pairs), 'available_old_bank': len(bank),
         'new_reference_builds': 0, 'actual_rebuilt277_overlap': overlap,
         'author_target_or_development_fallback': False, 'author_object_hash_comparison_only': True})
    save('inherited-source-object-pairs.json', pairs)
    save('native-family-bindings.json', families); save('namespace-aliases.json', aliases)
    save('source-order.json', [N])
    save('fresh277-overlap.json', {'actual_overlap': overlap,
         'reference_disposition_commit': '06bb278bd2cff40305d0102037e7661876865b5c',
         'uniform_old_library_strict_reaudit_claimed': False})
    for p in [Path(__file__), W / 'SOURCE_FREEZE.json', prior, reader,
              E / 'environment.json', E / 'inherited-source-object-pairs.json',
              E / 'native-family-bindings.json', E / 'namespace-aliases.json',
              E / 'source-order.json', E / 'fresh277-overlap.json']: pin(p)
    save('hashes-before.json', controls)
    print('PINNED', len(controls), 'old native families', len(families), flush=True)
    oldlog = run('bound-old-loader', prior, priorenv)
    loaded = {}
    for line in oldlog.splitlines():
        assert line.startswith('LOAD\t'), line
        _, m, p = line.split('\t'); assert m not in loaded; loaded[m] = p
    assert loaded == expected_old_loader
    source_log = run('fresh-whole-source', S, env, O / (N + '.olean'))
    audit = run('native-all-owned-and-literal-consumers', reader, env)
    actual = {}; decl = []; coverage = None
    for line in audit.splitlines():
        if line.startswith('LOAD\t'):
            _, m, p = line.split('\t'); assert m not in actual; actual[m] = p
        elif line.startswith('DECL\t'):
            _, n, internal, private, axioms = line.split('\t')
            decl.append({'name': n, 'internal': internal == 'true', 'private': private == 'true', 'axioms': axioms})
        elif line.startswith('COVERAGE\t'):
            _, stored, indexed = line.split('\t'); coverage = {'stored': int(stored), 'indexed': int(indexed)}
    obj = O / (N + '.olean')
    assert set(actual) == set(pairs) | {N} and actual[N] == str(obj) and not obj.is_symlink()
    assert len(decl) == len({d['name'] for d in decl}) == coverage['stored'] == coverage['indexed'] == 28
    assert sum(not d['internal'] and not d['private'] for d in decl) == 16
    assert sum(d['internal'] for d in decl) == 12 and not any(d['private'] for d in decl)
    assert {d['name'] for d in decl} == {d['name'] for d in read(A / 'evidence/all-owned.json')}
    for m, r in pairs.items():
        assert actual[m] == r['selected_object'] and str(Path(actual[m]).resolve(strict=True)) == r['physical_object']
    for selected, physical in aliases.items(): assert str(Path(selected).resolve(strict=True)) == physical
    after = {p: sha(p) for p in controls}; save('hashes-after.json', after)
    assert after == controls
    assert sha(obj) == runs[1]['object_sha256']
    fp = {N: {'source': str(S), 'source_sha256': sha(S), 'physical_object': str(obj),
              'selected_object': str(obj), 'object_sha256': sha(obj),
              'role': 'INDEPENDENT_PEER_FRESH_COMPLETE_SOURCE',
              'family': {str(p): sha(p) for p in O.glob(N + '.*') if p.is_file() and not p.is_symlink()}}}
    save('actual-loader.json', actual); save('all-owned.json', decl); save('coverage.json', coverage)
    save('fresh-source-object-pairs.json', fp); save('actual-source-object-pairs.json', pairs | fp)
    author_sha = read(A / 'evidence/fresh-source-object-pairs.json')[N]['object_sha256']
    v = {'status': 'INDEPENDENT_PUNCTURE_CLOSED_MARGIN_FRESH_STRICT_STD3_PASS',
         'at': datetime.now(timezone.utc).isoformat(), 'source_sha256': sha(S),
         'source_lines': len(S.read_text().splitlines()), 'target_object_sha256': sha(obj),
         'object_matches_author': sha(obj) == author_sha, 'fresh_whole_sources': 1,
         'new_reference_builds': 0, 'all_owned': len(decl), 'public': 16,
         'internal_generated': 12, 'private': 0, 'native_stored_indexed_sets_equal': True,
         'all_private_generated_included': True, 'standard_three_only': True, 'strict_safety': True,
         'actual_loader': len(actual), 'old_selected_modules': len(pairs),
         'old_roles': roles, 'actual_rebuilt277_overlap': overlap,
         'native_family_files': len(families), 'controlled_hashes': len(controls),
         'before_after_fixed': True, 'author_regular_artifacts_verified': len(af),
         'source_zero_diagnostics': source_log == '',
         'reader_warning_headers': runs[-1]['warning_headers'],
         'whole_halfspace_literal_consumer_compiled': True,
         'same_F_and_center_literal_consumer_compiled': True,
         'actual_seed_Unit_anchored_consumer_compiled': True,
         'arbitrary_index_anchored_family_without_whole_domain_LF_claimed': False,
         'author_target_or_development_fallback': False, 'root_integration_claimed': False,
         'whole_holes_or_S2_claimed': False, 'runs': runs}
    save('verification.json', v)
    print(json.dumps(v, indent=2), flush=True)
except BaseException as exc:
    save('failure.json', {'status': 'FAILED_ATTEMPT_PRESERVED', 'exception': repr(exc),
                          'traceback': traceback.format_exc()})
    raise
