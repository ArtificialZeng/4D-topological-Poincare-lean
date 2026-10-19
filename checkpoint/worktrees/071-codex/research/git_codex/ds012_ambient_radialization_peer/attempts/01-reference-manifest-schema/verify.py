"""Independent immutable DS012 snapshot gate. Old inputs are read-only and source-paired."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import os
import re
import subprocess
import time
import traceback

W = Path(__file__).resolve().parent
read = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
cfg = read(W / 'GATE_CONFIG.json')
E = W / 'evidence'
assert not E.exists(), 'Retain every attempt; never reuse target output slots.'
E.mkdir(); O = E / 'objects'; O.mkdir(); (E / 'logs').mkdir()
save = lambda n, v: (E / n).write_text(json.dumps(v, indent=2) + '\n')
controls, aliases, runs = {}, {}, []
base = {k: v for k, v in os.environ.items() if k in {
    'PATH', 'HOME', 'USER', 'LOGNAME', 'TMPDIR', 'TMP', 'TEMP', 'LANG', 'LC_ALL', 'LC_CTYPE', 'TZ'}}
base['PYTHONDONTWRITEBYTECODE'] = '1'


def pin(path, expected=None):
    path = Path(path).resolve(strict=True)
    key = str(path)
    if key in controls:
        assert expected is None or controls[key] == expected, ('conflicting pin', key)
        return
    value = sha(path)
    assert expected is None or value == expected, ('input drift', key, expected, value)
    controls[key] = value


def freeze(entry):
    root = Path(entry['root'])
    path = root / entry['manifest']
    pin(path, entry['manifest_sha256'])
    rows = read(path)['files']
    if isinstance(rows, dict):
        rows = [dict(v, path=k) if isinstance(v, dict) else {'path': k, 'sha256': v}
                for k, v in rows.items()]
    for row in rows:
        pin(root / row['path'], row['sha256'])


def run(label, source, env, output=None):
    command = [str(T), '-DautoImplicit=false', '-DmaxHeartbeats=8000000']
    command += ['--root=' + str(W / 'sources'), str(source), '-o', str(output),
                '-i', str(output.with_suffix('.ilean'))] if output else ['--stdin']
    start = time.monotonic()
    result = subprocess.run(command, cwd=W, env=env,
                            input=None if output else source.read_text(),
                            text=True, capture_output=True, timeout=600)
    text = result.stdout + result.stderr
    log = E / 'logs' / (label + '.log'); log.write_text(text)
    row = {'label': label, 'argv': command, 'exit_code': result.returncode,
           'seconds': time.monotonic() - start, 'source_sha256': sha(source),
           'object_sha256': sha(output) if output and output.exists() else None,
           'log_sha256': sha(log), 'output_bytes': len(text.encode()),
           'warning_headers': len(re.findall(r'^.*:\d+:\d+: warning:', text, re.M))}
    runs.append(row); save('runs.json', runs)
    print(label, result.returncode, len(text.encode()), round(row['seconds'], 2), flush=True)
    assert result.returncode == 0 and not re.search(r'\berror:|sorryAx|declaration uses .sorry.', text), text[-20000:]
    return text


try:
    for p in [W / 'GATE_CONFIG.json', W / 'SOURCE_FREEZE.json', Path(__file__), W / 'CL001_ACCEPTED_BINDING.json']:
        pin(p)
    sf = read(W / 'SOURCE_FREEZE.json')
    S = W / sf['source']; N = sf['module']
    assert N == cfg['module'] == 'AmbientRadial'
    pin(S, cfg['source_sha256']); assert sha(S) == sf['source_sha256']
    for row in sf['files']:
        pin(W / row['copy'], row['sha256'])
    T = Path(cfg['tool']); pin(T, cfg['tool_sha256'])
    version = subprocess.check_output([str(T), '--version'], env=base, text=True).strip()
    assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
    bank, providers, origins, fallback = {}, {}, {}, {}
    for entry in cfg['accepted_banks']:
        freeze(entry)
        root = Path(entry['root']); local = {}
        for rel in entry['source_object_ledgers']:
            pin(root / rel); local.update(read(root / rel))
        for rel in entry['companion_hash_ledgers']:
            pin(root / rel); fallback.update(read(root / rel))
        for m in local if entry['only_modules'] is None else entry['only_modules']:
            assert m != N
            r = local[m]
            if m in bank:
                assert (r['source_sha256'], r['object_sha256']) == (bank[m]['source_sha256'], bank[m]['object_sha256'])
                continue
            bank[m] = r
            providers[m] = Path(entry['root']) / entry['object_prefix']
            origins[m] = entry['acceptance_role']
    extra = read(cfg['extra_binding']); EX = W / 'accepted-extra'
    assert not EX.exists(); EX.mkdir()
    for path, value in extra['pins'].items():
        pin(path, value)
    pin(extra['source'], extra['source_sha256'])
    for path, value in extra['family'].items():
        pin(path, value)
        (EX / Path(path).name).symlink_to(Path(path))
    m = extra['module']; assert m not in bank and m != N
    bank[m] = extra; providers[m] = EX; origins[m] = extra['role']
    prefixes = [Path(p).resolve(strict=True) for p in cfg['LEAN_PATH_old_prefixes']]
    assert len(prefixes) == len(set(prefixes))
    for p in prefixes:
        assert '/deepseek/.lake/' not in str(p) and '/development/' not in str(p)
        assert not (p / (N + '.olean')).exists(), 'Author/development target fallback'
    prior = E / 'PriorLoader.input'
    prior.write_text('\n'.join(l for l in S.read_text().splitlines() if l.startswith('import ')) + '''
import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
    discovery = run('accepted-old-closure-discovery', prior, dict(base, LEAN_PATH=os.pathsep.join(map(str, prefixes))))
    loaded = {}
    for line in discovery.splitlines():
        assert line.startswith('LOAD\t'), line
        _, m, path = line.split('\t'); assert m not in loaded; loaded[m] = path
    assert N not in loaded and set(loaded) <= set(bank), ('Unpaired actual old module', set(loaded) - set(bank))
    pairs, families, roles = {}, {}, {}
    suffixes = ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig', '.ilean']
    for m, selected in loaded.items():
        r = bank[m]; source = Path(r['source']).resolve(strict=True); obj = Path(r['physical_object']).resolve(strict=True)
        expected = providers[m] / Path(*m.split('.')).with_suffix('.olean')
        assert selected == str(expected) and Path(selected).resolve(strict=True) == obj, ('Wrong physical selection', m, selected, str(obj))
        pin(source, r['source_sha256']); pin(obj, r['object_sha256'])
        oldfamily = r.get('family', {})
        fh = {x['physical']: x['sha256'] for x in oldfamily} if isinstance(oldfamily, list) else oldfamily
        family = []
        for suffix in suffixes:
            p = obj.with_suffix(suffix)
            if not p.is_file():
                continue
            value = r['object_sha256'] if suffix == '.olean' else fh.get(str(p), fallback.get(str(p)))
            assert value is not None, ('Unbound native companion', m, str(p))
            alias = expected.with_suffix(suffix)
            assert alias.resolve(strict=True) == p
            pin(p, value); aliases[str(alias)] = str(p); families[str(p)] = value
            family.append({'selected': str(alias), 'physical': str(p), 'sha256': value})
        role = r.get('role', r.get('credit', 'PRIOR_EXACT_SOURCE_OBJECT'))
        roles[role] = roles.get(role, 0) + 1
        pairs[m] = {'source': str(source), 'source_sha256': r['source_sha256'],
                    'physical_object': str(obj), 'object_sha256': r['object_sha256'],
                    'selected_object': selected, 'family': family,
                    'inherited_role': role, 'evidence_origin': origins[m], 'old_not_rebuilt': True}
    assert len(pairs) == 4892, 'Unexpected actual old closure; preserve instead of widening.'
    reference_root = W.parent / 'ds006_inherited_rebuild'
    reference_final = reference_root / 'FINAL_FREEZE.json'
    pin(reference_final, '572a9eae38ffd51c1b42d1a8df59b30c02b46e1994b6819ef6b16085a75ff71e')
    reference_rows = read(reference_final)['files']
    reference_expected = next(r['sha256'] for r in reference_rows
                              if r['path'] == 'evidence/fresh-source-object-pairs.json')
    reference_path = reference_root / 'evidence/fresh-source-object-pairs.json'
    pin(reference_path, reference_expected)
    reference_modules = read(reference_path)
    overlap = sorted(set(pairs) & set(reference_modules))
    save('fresh277-overlap.json', {'modules': overlap, 'count': len(overlap),
         'reference_disposition': cfg['old_reference_disposition'], 'historical_old_strict_FAIL_preserved': True})
    env = dict(base, LEAN_PATH=os.pathsep.join(map(str, [O] + prefixes)))
    assert not list(O.iterdir())
    save('environment.json', {'tool': str(T), 'tool_sha256': sha(T), 'tool_version': version,
         'LEAN_PATH': env['LEAN_PATH'], 'fresh_sources': [N], 'initial_target_slots_absent': True,
         'source_snapshot_commit': cfg['snapshot_commit'], 'old_modules': len(pairs),
         'old_roles': roles, 'reference277_overlap': overlap, 'author_target_fallback': False,
         'old_countable_peer_root_L1_separate_from_native_provenance': True})
    save('inherited-source-object-pairs.json', pairs); save('native-family-bindings.json', families)
    save('namespace-aliases.json', aliases)
    reader = E / 'AllOwned.input'
    reader.write_text('''import AmbientRadial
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
  if env.header.moduleNames[idx]! == `AmbientRadial then
   for ci in env.header.moduleData[idx]!.constants do
    let n := ci.name
    stored := stored.push n
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected target safety {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected target axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\tAmbientRadial\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
 for (n, _) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   if env.header.moduleNames[i.toNat]! == `AmbientRadial then indexed := indexed.push n
 unless stored.size == indexed.size && stored.all indexed.contains do
  throwError "Target native stored/indexed declaration mismatch {stored.size}/{indexed.size}"
 liftIO <| IO.println s!"COVERAGE\\t{stored.size}\\t{indexed.size}"
#check @DSTubeModel.exists_ambient_radialization_core
#check @DSTubeModel.exists_ambient_radialization_gen
#check @DSTubeModel.exists_ambient_radialization
#check DSTubeModel.calibration_fin2
#check DSTubeModel.calibration_infinite
#check DSTubeModel.calibration_general
#print axioms DSTubeModel.exists_ambient_radialization_gen
#print axioms DSTubeModel.exists_ambient_radialization
#print axioms DSTubeModel.calibration_fin2
#print axioms DSTubeModel.calibration_infinite
#print axioms DSTubeModel.calibration_general
example : Nonempty (DSTubeModel.AmbientRadialization (fun i : Fin 0 => (Fin.elim0 i : DSTubeModel.P0))) := by
 apply DSTubeModel.exists_ambient_radialization
 · intro i; exact Fin.elim0 i
 · exact locallyFinite_of_finite _
 · intro i; exact Fin.elim0 i
''')
    for p in [prior, reader, E / 'environment.json', E / 'inherited-source-object-pairs.json',
              E / 'native-family-bindings.json', E / 'namespace-aliases.json', E / 'fresh277-overlap.json']:
        pin(p)
    save('hashes-before.json', controls)
    source_text = run('fresh-complete-AmbientRadial', S, env, O / (N + '.olean'))
    fresh = {str(p): sha(p) for p in O.iterdir() if p.is_file()}
    save('fresh-native-hashes-before-audit.json', fresh)
    text = run('native-all-stored-owned-and-literal-consumers', reader, env)
    actual, declarations, coverage = {}, [], None
    for line in text.splitlines():
        if line.startswith('LOAD\t'):
            _, m, path = line.split('\t'); assert m not in actual; actual[m] = path
        elif line.startswith('DECL\t'):
            _, m, name, internal, private, axioms = line.split('\t')
            declarations.append({'module': m, 'name': name, 'internal': internal == 'true',
                                 'private': private == 'true', 'axioms': axioms})
        elif line.startswith('COVERAGE\t'):
            _, n, k = line.split('\t'); coverage = {'stored': int(n), 'indexed': int(k)}
    assert len(declarations) == len({d['name'] for d in declarations}) == coverage['stored'] == coverage['indexed'] == cfg['expected_owned']
    assert set(actual) == set(pairs) | {N} and actual[N] == str(O / (N + '.olean'))
    for m, row in pairs.items():
        assert actual[m] == row['selected_object'] and str(Path(actual[m]).resolve(strict=True)) == row['physical_object']
    for alias, physical in aliases.items():
        assert str(Path(alias).resolve(strict=True)) == physical
    fresh_after = {str(p): sha(p) for p in O.iterdir() if p.is_file()}
    save('fresh-native-hashes-after-audit.json', fresh_after); assert fresh_after == fresh
    after = {p: sha(p) for p in controls}
    save('hashes-after.json', after); assert after == controls
    warnings = re.findall(r'^.*:\d+:\d+: warning:.*$', source_text, re.M)
    save('source-warning-headers.json', warnings)
    save('actual-loader.json', actual); save('all-owned.json', declarations); save('coverage.json', coverage)
    fresh_pair = {N: {'source': str(S), 'source_sha256': sha(S),
        'physical_object': str(O / (N + '.olean')), 'selected_object': str(O / (N + '.olean')),
        'object_sha256': sha(O / (N + '.olean')), 'family': fresh,
        'role': 'INDEPENDENT_FRESH_COMMITTED_DEEPSEEK_COMPLETE_SOURCE', 'proof_author': 'DeepSeek'}}
    save('fresh-source-object-pairs.json', fresh_pair); save('actual-source-object-pairs.json', pairs | fresh_pair)
    result = {'status': 'INDEPENDENT_DS012_FRESH1_ALL97_STRICT_STD3_PASS', 'utc': datetime.now(timezone.utc).isoformat(),
        'source_commit': cfg['snapshot_commit'], 'source_sha256': sha(S), 'source_lines': len(S.read_text().splitlines()),
        'fresh_whole_sources': 1, 'all_owned': len(declarations),
        'public': sum(not d['internal'] and not d['private'] for d in declarations),
        'private': sum(d['private'] for d in declarations),
        'internal_including_private': sum(d['internal'] for d in declarations),
        'stored_indexed_sets_equal': True, 'strict_target_safety': True, 'standard_three_only_targets': True,
        'source_warning_headers': len(warnings), 'source_diagnostics_preserved': True,
        'actual_loader': len(actual), 'old_modules': len(pairs), 'old_roles': roles,
        'native_family_files': len(families), 'controlled_hashes': len(controls), 'before_after_fixed': True,
        'unpaired_old': 0, 'new_reference_builds': 0, 'reference277_overlap': overlap,
        'historical_reference_strict_FAIL_not_relabelled': True, 'target_or_development_fallback': False,
        'old_math_not_rebuilt_or_newly_reviewed': True, 'literal_Fin0_consumer': True,
        'general_positive_R_and_same_original_P0_H': True, 'source_calibrations_freshly_compiled': ['Fin2', 'infinite-collinear', 'general-R=1/2'],
        'root_acceptance_claimed': False, 'full_B_S2_Poincare_claimed': False, 'runs': runs}
    save('verification.json', result)
    print(json.dumps(result, indent=2), flush=True)
except BaseException as error:
    save('failure.json', {'status': 'FAILED_ATTEMPT_PRESERVED', 'exception': repr(error), 'traceback': traceback.format_exc()})
    raise
