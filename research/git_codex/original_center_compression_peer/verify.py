"""Independent fresh4 reproduction. Narrowly adapted author mechanical runner; mathematical review is separate. All original sources and accepted banks read-only."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time, traceback
R = Path(__file__).resolve().parent
W = Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_center_compression')
CONFIG = R / 'FORMAL_INPUTS.json'
read = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert CONFIG.is_file(), 'Wait for actual DS010 peer/acceptance; do not substitute development.'
cfg = read(CONFIG)
assert cfg['DS010_independent_accepted'] is True
E = R / cfg.get('evidence_directory', 'evidence')
assert not E.exists(), 'Preserve every attempt; choose a new evidence directory.'
E.mkdir(); O = E / 'objects'; O.mkdir(); (E / 'logs').mkdir()
save = lambda n, v: (E / n).write_text(json.dumps(v, indent=2) + '\n')
controls = {}; aliases = {}; runs = []
def pin(p, expected=None):
    p = Path(p).resolve(strict=True)
    if str(p) in controls:
        assert expected is None or controls[str(p)] == expected, ('conflicting input', str(p))
        return
    h = sha(p)
    assert expected is None or h == expected, ('input drift', str(p), expected, h)
    controls[str(p)] = h

def freeze_index(root, manifest, expected):
    p = root / manifest
    pin(p, expected)
    f = read(p)['files']
    f = {r['path']: r for r in f} if isinstance(f, list) else f
    for rel, row in f.items():
        pin(root / rel, row['sha256'] if isinstance(row, dict) else row)
    return f

base = {k: v for k, v in os.environ.items() if k in {
    'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
base['PYTHONDONTWRITEBYTECODE'] = '1'
def run(label, source, env, out=None):
    cmd = [str(T), '-DautoImplicit=false', '-DmaxHeartbeats=4000000']
    cmd += ['--root=' + str(W), str(source), '-o', str(out), '-i', str(out.with_suffix('.ilean'))] if out else ['--stdin']
    start = time.monotonic()
    r = subprocess.run(cmd, cwd=W, env=env, input=None if out else source.read_text(), text=True,
                       capture_output=True, timeout=300)
    txt = r.stdout + r.stderr
    log = E / 'logs' / (label + '.log'); log.write_text(txt)
    row = {'label': label, 'argv': cmd, 'exit_code': r.returncode, 'seconds': time.monotonic() - start,
           'source_sha256': sha(source), 'object_sha256': sha(out) if out and out.exists() else None,
           'log_sha256': sha(log), 'output_bytes': len(txt.encode()),
           'warning_headers': len(re.findall(r'\bwarning:', txt))}
    runs.append(row); save('runs.json', runs)
    print(label, r.returncode, len(txt.encode()), round(row['seconds'], 2), flush=True)
    assert r.returncode == 0 and not re.search(r'\berror:|sorryAx|declaration uses .sorry.', txt), txt[-16000:]
    return txt

try:
    pin(CONFIG); pin(Path(__file__))
    author_manifest = freeze_index(W, 'FINAL_FREEZE.json', '3b2275bfdc2dadd3e839eb67446f8b8d532abad0d767685eb66ef8959babda04')
    save('author-freeze-check.json', {'checked': len(author_manifest), 'all_exact': True, 'author_target_objects_only_controlled_not_loaded': True})
    sf = read(W / 'SOURCE_FREEZE.json'); order = sf['source_order']; sources = sf['sources']
    assert len(order) == len(set(order)) == 4
    pin(W / 'SOURCE_FREEZE.json')
    for name in order: pin(W / (name + '.lean'), sources[name]['source_sha256'])
    for rel in ['TARGET.md', 'PROOF_NOTES.md', 'DEPENDENCY_REPORT.md']: pin(W / rel)
    T = Path(cfg['tool']); pin(T, cfg['tool_sha256'])
    version = subprocess.check_output([str(T), '--version'], text=True, env=base).strip()
    assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
    bank = {}; module_prefix = {}; bank_origin = {}; ledger_paths = []; fallback_hashes = {}
    for entry in cfg['accepted_banks']:
        root = Path(entry['root']).resolve(strict=True)
        freeze_index(root, entry['manifest'], entry['manifest_sha256'])
        if entry.get('acceptance_file'):
            pin(entry['acceptance_file'], entry['acceptance_sha256'])
        selected = entry.get('only_modules')
        local = {}
        for rel in entry['source_object_ledgers']:
            p = root / rel; pin(p); ledger_paths.append(str(p)); local.update(read(p))
        for rel in entry.get('companion_hash_ledgers', []):
            p = root / rel; pin(p); fallback_hashes.update(read(p))
        prefix = (root / entry['object_prefix']).resolve(strict=True)
        chosen = set(local) if selected is None else set(selected)
        assert chosen <= set(local), ('missing accepted modules', chosen - set(local))
        for m in chosen:
            assert m not in order
            r = local[m]
            if m in bank:
                old = bank[m]
                assert (old['source_sha256'], old['object_sha256']) == (r['source_sha256'], r['object_sha256'])
                continue
            bank[m] = r; module_prefix[m] = prefix; bank_origin[m] = str(root)
    assert 'FinitePointCell' in bank and 'BoundedFinitePointMove' in bank
    prefixes = [Path(p).resolve(strict=True) for p in cfg['LEAN_PATH_old_prefixes']]
    assert len(prefixes) == len(set(prefixes))
    assert not any('/development/' in str(p) for p in prefixes)
    for p in prefixes:
        for m in order: assert not (p / Path(*m.split('.')).with_suffix('.olean')).exists()
    prior = E / 'PriorLoader.input'
    imports = []
    for m in order:
        for line in (W / (m + '.lean')).read_text().splitlines():
            if line.startswith('import ') and line[7:].strip() not in order and line not in imports:
                imports.append(line)
    prior.write_text('\n'.join(imports) + '''
import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
    oldenv = dict(base, LEAN_PATH=os.pathsep.join(map(str, prefixes)))
    text = run('old-closure-discovery', prior, oldenv)
    loaded = {}
    for line in text.splitlines():
        assert line.startswith('LOAD\t'), line
        _, m, p = line.split('\t'); assert m not in loaded; loaded[m] = p
    assert set(loaded) <= set(bank) and not set(loaded) & set(order)
    pairs = {}; families = {}; roles = {}
    suffixes = ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig', '.ilean']
    for m, selected in loaded.items():
        r = bank[m]; src = Path(r['source']).resolve(strict=True); obj = Path(r['physical_object']).resolve(strict=True)
        expected = module_prefix[m] / Path(*m.split('.')).with_suffix('.olean')
        assert selected == str(expected) and Path(selected).resolve(strict=True) == obj, ('wrong actual selection', m, selected, expected)
        pin(src, r['source_sha256']); pin(obj, r['object_sha256'])
        rf = r.get('family', {})
        fh = {x['physical']: x['sha256'] for x in rf} if isinstance(rf, list) else rf
        family = []
        for suf in suffixes:
            p = obj.with_suffix(suf)
            if not p.is_file(): continue
            h = r['object_sha256'] if suf == '.olean' else fh.get(str(p), fallback_hashes.get(str(p)))
            assert h is not None, ('unbound companion', m, str(p))
            q = expected.with_suffix(suf); assert q.resolve(strict=True) == p
            pin(p, h); aliases[str(q)] = str(p); families[str(p)] = h
            family.append({'selected': str(q), 'physical': str(p), 'sha256': h})
        role = r.get('role', r.get('credit', 'PRIOR_SOURCE_BACKED_FRESH'))
        roles[role] = roles.get(role, 0) + 1
        pairs[m] = {'source': str(src), 'source_sha256': r['source_sha256'],
                    'physical_object': str(obj), 'object_sha256': r['object_sha256'],
                    'selected_object': selected, 'family': family,
                    'inherited_role': role, 'accepted_bank': bank_origin[m], 'old_not_rebuilt': True}
    env = dict(base, LEAN_PATH=os.pathsep.join(map(str, [O] + prefixes)))
    assert not list(O.iterdir())
    save('environment.json', {'tool': str(T), 'tool_sha256': sha(T), 'tool_version': version,
        'LEAN_PATH': env['LEAN_PATH'], 'fresh_whole_sources': order, 'initial_target_slots_absent': True,
        'accepted_input_config': str(CONFIG), 'actual_old_modules': len(pairs), 'new_reference_builds': 0,
        'development_or_author_target_fallback': False, 'old_reference_disposition': cfg['old_reference_disposition']})
    save('source-order.json', order); save('inherited-source-object-pairs.json', pairs)
    save('native-family-bindings.json', families); save('namespace-aliases.json', aliases)
    reader = E / 'AllOwned.input'
    targets = ', '.join('`' + m for m in order)
    reader.write_text('''import OriginalCenterCompression
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[''' + targets + ''']
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 let mut stored : Array Name := #[]
 let mut indexed : Array Name := #[]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for idx in [:env.header.moduleNames.size] do
  let m := env.header.moduleNames[idx]!
  if targets.contains m then
   for ci in env.header.moduleData[idx]!.constants do
    let n := ci.name
    stored := stored.push n
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected safety {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
 for (n, _) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   if targets.contains env.header.moduleNames[i.toNat]! then indexed := indexed.push n
 unless stored.size == indexed.size && stored.all indexed.contains do
  throwError "Native declaration coverage mismatch"
 liftIO <| IO.println s!"COVERAGE\\t{stored.size}\\t{indexed.size}"
#check @OriginalCenterCompression.exists_original_center_compression
#check OriginalCenterCompression.zero_and_positive_center_calibration
#print axioms OriginalCenterCompression.exists_original_center_compression
#print axioms OriginalCenterCompression.zero_and_positive_center_calibration
example {M ι : Type*} [MetricSpace M]
 [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [ContractibleSpace M]
 (f : ι → M) (hf : Function.Injective f)
 (hLF : LocallyFinite (fun i => ({f i} : Set M)))
 (E : Set M) (hE : IsOpen E) (hne : E.Nonempty) (hbad : {i | f i ∉ E}.Finite) :
 ∃ H : M ≃ₜ M, IsCompact (closure {x : M | H x ≠ x}) ∧
   (∀ i, H (f i) ∈ E) ∧ (∀ i, f i ∈ E → H (f i) = f i) :=
 OriginalCenterCompression.exists_original_center_compression f hf hLF E hE hne hbad
example : ∃ H : OriginalCenterCompression.E4 ≃ₜ OriginalCenterCompression.E4,
    IsCompact (closure {x | H x ≠ x}) ∧
    (∀ i : Fin 0, H ((fun _ : Fin 0 => (0 : OriginalCenterCompression.E4)) i) ∈ (Set.univ : Set OriginalCenterCompression.E4)) ∧
    (∀ i : Fin 0, ((fun _ : Fin 0 => (0 : OriginalCenterCompression.E4)) i) ∈ (Set.univ : Set OriginalCenterCompression.E4) →
      H ((fun _ : Fin 0 => (0 : OriginalCenterCompression.E4)) i) = (0 : OriginalCenterCompression.E4)) := by
  exact OriginalCenterCompression.exists_original_center_compression
    (fun _ : Fin 0 => (0 : OriginalCenterCompression.E4))
    (by intro i; exact Fin.elim0 i) (locallyFinite_of_finite _)
    Set.univ isOpen_univ ⟨0, Set.mem_univ _⟩ (Set.toFinite _)
''')
    for p in [prior, reader, E / 'environment.json', E / 'source-order.json',
              E / 'inherited-source-object-pairs.json', E / 'native-family-bindings.json', E / 'namespace-aliases.json']: pin(p)
    save('hashes-before.json', controls)
    fresh_locks = {}
    for m in order:
        txt = run('fresh-' + m, W / (m + '.lean'), env, O / (m + '.olean'))
        assert txt == '', ('new source diagnostic', m, txt)
        for artifact in O.glob(m + '.*'):
            if artifact.is_file(): fresh_locks[str(artifact)] = sha(artifact)
    save('fresh-native-hashes-before-audit.json', fresh_locks)
    txt = run('native-all-owned-and-literal-consumer', reader, env)
    assert not re.search(r'\bwarning:', txt)
    actual = {}; decl = []; coverage = None
    for line in txt.splitlines():
        if line.startswith('LOAD\t'):
            _, m, p = line.split('\t'); assert m not in actual; actual[m] = p
        elif line.startswith('DECL\t'):
            _, m, n, internal, private, axs = line.split('\t')
            decl.append({'module': m, 'name': n, 'internal': internal == 'true', 'private': private == 'true', 'axioms': axs})
        elif line.startswith('COVERAGE\t'):
            _, n, k = line.split('\t'); coverage = {'stored': int(n), 'indexed': int(k)}
    assert set(actual) == set(pairs) | set(order)
    for m, r in pairs.items(): assert actual[m] == r['selected_object'] and str(Path(actual[m]).resolve()) == r['physical_object']
    for m in order: assert actual[m] == str(O / (m + '.olean'))
    assert len(decl) == len({d['name'] for d in decl}) == coverage['stored'] == coverage['indexed']
    for a, p in aliases.items(): assert str(Path(a).resolve(strict=True)) == p
    fresh_after = {p: sha(p) for p in fresh_locks}
    save('fresh-native-hashes-after-audit.json', fresh_after); assert fresh_after == fresh_locks
    after = {p: sha(p) for p in controls}; save('hashes-after.json', after); assert after == controls
    save('actual-loader.json', actual); save('all-owned.json', decl); save('coverage.json', coverage)
    fresh = {m: {'source': str(W / (m + '.lean')), 'source_sha256': sha(W / (m + '.lean')),
        'physical_object': str(O / (m + '.olean')), 'selected_object': str(O / (m + '.olean')),
        'object_sha256': sha(O / (m + '.olean')), 'role': 'INDEPENDENT_FRESH_COMPLETE_SOURCE',
        'family': {str(p): sha(p) for p in O.glob(m + '.*') if p.is_file()}} for m in order}
    save('fresh-source-object-pairs.json', fresh); save('actual-source-object-pairs.json', pairs | fresh)
    count = {m: sum(d['module'] == m for d in decl) for m in order}
    result = {'status': 'INDEPENDENT_ORIGINAL_CENTER_COMPRESSION_FRESH4_STRICT_STD3_PASS',
        'at': datetime.now(timezone.utc).isoformat(), 'fresh_whole_sources': 4, 'source_lines': sum(sources[m]['lines'] for m in order),
        'all_owned': len(decl), 'per_module': count, 'public': sum(not d['internal'] and not d['private'] for d in decl),
        'private': sum(d['private'] for d in decl), 'internal_including_private': sum(d['internal'] for d in decl),
        'all_private_generated_included': True, 'stored_indexed_sets_equal': True,
        'source_zero_diagnostics': True, 'strict_safety_new_owned': True, 'standard_three_only_new_owned': True,
        'actual_loader': len(actual), 'old_modules': len(pairs), 'old_inherited_roles': roles,
        'native_family_files': len(families), 'controlled_hashes': len(controls), 'before_after_fixed': True,
        'new_reference_builds': 0, 'old_reference_disposition': cfg['old_reference_disposition'],
        'DS010_exact_peer_reused': True, 'DS010_root_acceptance_at_gate_start': cfg['DS010_root_acceptance_at_gate_start'], 'old_library_not_freshly_rebuilt_or_reviewed': True,
        'author_target_or_development_fallback': False, 'literal_original_terminal_checked': True,
        'genuine_bad_and_good_original_center_calibration': True,
        'full_tube_family_or_S2_claimed': False, 'independent_review_claimed': True, 'root_integration_claimed': False,
        'runs': runs}
    save('verification.json', result); print(json.dumps(result, indent=2), flush=True)
except BaseException as ex:
    save('failure.json', {'status': 'FAILED_ATTEMPT_PRESERVED', 'exception': repr(ex), 'traceback': traceback.format_exc()})
    raise
