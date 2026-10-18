"""Strict fresh nine modules + umbrella; --staged provides preparatory evidence only."""
from common import *
import importlib.util, os, subprocess, sys, time, traceback
sys.dont_write_bytecode = True
STAGED = '--staged' in sys.argv
TAG = 'staged' if STAGED else 'fresh'
OUT = EV / (TAG + '-objects')
assert not OUT.exists(), ('Preserve existing evidence; use a new bounded run directory', OUT)
OUT.mkdir()
plan = load(EV / ('manifest-preparation.json' if STAGED else 'manifest.json'))
old = load(EV / 'old768-canonical-source-hashes.json')
oldobjects = load(EV / 'old768-native-object-hashes.json')
prior = load(EV / 'old18432-name-owners.json')
assert len(old) == 768 and len(prior) == 18432
assert all(peer_record(n)['status'] == 'PASS' for n in NAMES)
assert all(sha(ROOT / p) == h for p, h in old.items())
assert all(sha(p) == h for p, h in oldobjects.items())
# Lean selects a namespace root as a unit: the fresh Poincare4D namespace must
# expose the accepted old module families through read-only symlinks.
overlay = {}
for oldpath, digest in oldobjects.items():
    target = Path(oldpath)
    link = OUT / target.relative_to(NATIVE)
    link.parent.mkdir(parents=True, exist_ok=True)
    assert not link.exists() and not link.is_symlink()
    link.symlink_to(target)
    overlay[str(link)] = {'target': str(target), 'sha256': digest}
save(TAG + '-readonly-overlay.json', overlay)
source_root = EV / 'staged-sources' if STAGED else FORMAL
mods = {r['module']: source_root / Path(*r['module'].split('.')).with_suffix('.lean') for r in plan['sources']}
if STAGED:
    assert not source_root.exists()
    source_root.mkdir()
    for r in plan['sources']:
        text, _, _ = rewritten(r['original_module'])
        p = mods[r['module']]
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
    u = (FORMAL / 'Poincare4D.lean').read_bytes()
    assert sha(FORMAL / 'Poincare4D.lean') == plan['umbrella_before_sha256']
    (source_root / 'Poincare4D.lean').write_bytes(u + (b'' if u.endswith(b'\n') else b'\n') + ('\n'.join(plan['planned_umbrella_imports']) + '\n').encode())
else:
    assert load(EV / 'promotion.json')['proof_bodies_preserved']
    assert source_inventory() == {**old, **{r['destination']: r['rewritten_sha256'] for r in plan['sources']}}
assert all(sha(mods[r['module']]) == r['rewritten_sha256'] for r in plan['sources'])
BASE = list(map(Path, load(PREV / 'fresh-environment.json')['LEAN_PATH'].split(':')[1:]))
assert all('/research/' not in str(p) for p in BASE)
assert NATIVE in BASE
shorts = set(MAP)
for r in plan['sources']:
    f = Path(*r['module'].split('.')).with_suffix('.olean')
    assert not any((p / f).exists() for p in BASE), ('New module already has a native object', r['module'])
for n in shorts:
    assert not any((p / (n + '.olean')).exists() for p in BASE)
REFSRC = ROOT / 'stable435/differential-geometry'
SEARCH = [source_root, FORMAL, REFSRC] + sorted(p for p in (FORMAL / '.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')) + [TOOL.parent.parent / 'src/lean', TOOL.parent.parent / 'src/lean/lake']
sp = importlib.util.spec_from_file_location('accepted_header_parser', ROOT / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(sp)
sp.loader.exec_module(parser)
def imports(p):
    result, prelude = [], False
    for line in parser.without_comments(p.read_text()).splitlines():
        line = line.strip()
        if not line or line == 'module': continue
        if line == 'prelude': prelude = True; continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not m: break
        result.extend(m[1].split())
    if not prelude and 'Init' not in result: result.insert(0, 'Init')
    return result
resolved, edges, order = {}, {}, []
def resolve(m):
    if m in resolved: return
    rel = Path(*m.split('.')).with_suffix('.lean')
    p = next((b / rel for b in SEARCH if (b / rel).is_file()), None)
    assert p, ('Missing actual source', m)
    resolved[m], edges[m] = p.resolve(), imports(p)
    for dep in edges[m]: resolve(dep)
    order.append(m)
oldmods = {str(Path(p).relative_to('stable435/formal').with_suffix('')).replace('/', '.') for p in old}
for m in ['Poincare4D'] + sorted(oldmods): resolve(m)
assert set(mods) <= set(resolved)
assert not shorts.intersection(resolved)
tracked, cache = {}, {}
for m, p in resolved.items():
    tracked[str(p)] = sha(p)
    if m in mods or m == 'Poincare4D': continue
    rel = Path(*m.split('.')).with_suffix('.olean')
    obj = next((b / rel for b in BASE if (b / rel).is_file()), None)
    assert obj and '/research/' not in str(obj.resolve()), ('Non-native old dependency', m, obj)
    cache[m] = {'source': str(p), 'object': str(obj.resolve()), 'sha256': sha(obj)}
    for a in family(obj):
        if a.is_file(): tracked[str(a.resolve())] = sha(a)
for r in plan['sources']:
    tracked[str(ROOT / r['source'])] = r['source_sha256']
    review = peer_record(r['original_module'])
    assert review['sha256'] == r['peer_review']['sha256']
    tracked[str(ROOT / review['path'])] = review['sha256']
for d in plan['baseline_evidence']: tracked[str(ROOT / d['path'])] = d['sha256']
tracked.update({str(ROOT / p): h for p, h in old.items()})
tracked.update(oldobjects)
for p in [Path(__file__), EV / 'common.py', TOOL, FORMAL / 'Poincare4D.lean', ROOT / 'research/build435stable/verify-current.py']:
    tracked[str(p.resolve())] = sha(p)
for d in [FORMAL, REFSRC] + [p for p in (FORMAL / '.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]:
    for name in ['lakefile.toml', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain']:
        if (d / name).is_file(): tracked[str((d / name).resolve())] = sha(d / name)
audit = '''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[TARGETS]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
  for (n, info) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if m.toString.startsWith "Poincare4D." then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected old/new axioms {n}: {ax}"
        if info.isUnsafe || info.isPartial then throwError "Unsafe or partial old/new declaration {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by old/new {n}"
        match info with
        | .axiomInfo _ => throwError "Own old/new axiom {n}"
        | _ => pure ()
        liftIO <| IO.println s!"CENSUS\\t{m}\\t{n}"
        liftIO <| IO.println s!"ALLAX\\t{m}\\t{n}\\t{ax.toList}"
      if targets.contains m || m == `Poincare4D then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        if info.isUnsafe || info.isPartial then throwError "Unsafe or partial declaration {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        match info with
        | .axiomInfo _ => throwError "New axiom {n}"
        | _ => pure ()
        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{ax.toList}"
'''.replace('TARGETS', ', '.join('`' + m for m in sorted(mods)))
audit_path = EV / (TAG + '-AllDeclarations.lean')
audit_path.write_text('import Poincare4D\n' + ''.join('import ' + m + '\n' for m in sorted(oldmods)) + audit + '\n#check EdwardsKirbyIndexThree.exists_original_indexThree_deformation\n#check EdwardsKirbyTopHandle.exists_top_index_handle_deformation\n')
tracked[str(audit_path.resolve())] = sha(audit_path)
for control in ['preview-manifest.json','manifest.json','promotion.json','ROOT_AUTHORIZATION.json','PREFLIGHT_FREEZE.json']:
    if (EV / control).is_file(): tracked[str((EV / control).resolve())] = sha(EV / control)
assert all(sha(p) == h for p, h in tracked.items())
env = os.environ.copy()
for k in ['LEAN_SYSROOT', 'LEAN_SRC_PATH']: env.pop(k, None)
env['LEAN_PATH'] = ':'.join(map(str, [OUT] + BASE))
save(TAG + '-environment.json', {'tool': str(TOOL), 'cwd': str(FORMAL), 'LEAN_PATH': env['LEAN_PATH'], 'source_root': str(source_root), 'staged_only': STAGED})
tracked[str((EV / (TAG + '-environment.json')).resolve())] = sha(EV / (TAG + '-environment.json'))
save(TAG + '-source-headers.json', {m: str(p) for m, p in resolved.items()})
save(TAG + '-import-edges.json', edges)
save(TAG + '-dependency-order.json', order)
save(TAG + '-native-cache-reuse.json', cache)
save(TAG + '-hashes-before.json', tracked)
runs = []
def run(stage, source, output=None):
    root = source_root if output else EV
    cmd = [str(TOOL), '-DautoImplicit=false', '-DmaxHeartbeats=8000000', '--root=' + str(root), str(source)]
    if output:
        output.parent.mkdir(parents=True, exist_ok=True)
        cmd += ['-o', str(output)]
    start = time.monotonic()
    p = subprocess.run(cmd, cwd=FORMAL, env=env, capture_output=True, text=True)
    log = p.stdout + p.stderr
    (EV / (TAG + '-' + stage + '.log')).write_text(log)
    warning_count = log.count('warning:')
    runs.append({'stage': stage, 'command': cmd, 'exit_code': p.returncode, 'diagnostic_bytes': len(log.encode()), 'warnings': warning_count, 'seconds': time.monotonic() - start})
    save(TAG + '-runs.json', runs)
    print(TAG, stage, p.returncode, len(log.encode()), flush=True)
    assert p.returncode == 0 and 'error:' not in log, log
    if output:
        assert not log, log
    else: assert not warning_count, log
    return log
try:
    for m in order:
        if m in mods: run(m, mods[m], OUT / Path(*m.split('.')).with_suffix('.olean'))
    run('Poincare4D', source_root / 'Poincare4D.lean', OUT / 'Poincare4D.olean')
    log = run('all-declarations', audit_path)
    loaded, census, decl, allax = {}, {}, [], {}
    for line in log.splitlines():
        if line.startswith('LOAD\t'):
            _, m, p = line.split('\t'); loaded[m] = p
        elif line.startswith('CENSUS\t'):
            _, m, n = line.split('\t'); assert n not in census; census[n] = m
        elif line.startswith('ALLAX\t'):
            _, m, n, ax = line.split('\t'); allax[n] = {'module': m, 'axioms': [a.strip() for a in ax.strip('[]').split(',') if a.strip()]}
        elif line.startswith('DECL\t'):
            _, m, n, internal, private, ax = line.split('\t')
            decl.append({'module': m, 'name': n, 'internal': internal == 'true', 'private': private == 'true', 'axioms': [a.strip() for a in ax.strip('[]').split(',') if a.strip()]})
    assert set(allax) == set(census)
    save(TAG + '-all-owned-axioms.json', allax)
    assert set(loaded) == set(resolved), ('Actual loader/header mismatch', set(loaded) ^ set(resolved))
    for m in set(mods) | {'Poincare4D'}:
        p = OUT / Path(*m.split('.')).with_suffix('.olean')
        assert Path(loaded[m]) == p and p.is_file() and not p.is_symlink()
    for m, d in cache.items():
        assert Path(loaded[m]).resolve() == Path(d['object']) and sha(loaded[m]) == d['sha256']
    assert not shorts.intersection(loaded)
    assert {n: m for n, m in census.items() if m in oldmods} == prior, 'Old names or owners changed'
    assert len(census) - len(prior) == sum(d['module'] in mods for d in decl)
    assert not any(d['module'] == 'Poincare4D' for d in decl), 'Umbrella unexpectedly declares constants'
    assert all(sha(p) == h for p, h in tracked.items())
    assert all(Path(p).is_symlink() and str(Path(p).resolve()) == d['target'] for p, d in overlay.items())
    actual = source_inventory()
    expected = old if STAGED else {**old, **{r['destination']: r['rewritten_sha256'] for r in plan['sources']}}
    assert actual == expected
    counts = {m: {'compiled': sum(d['module'] == m for d in decl), 'public': sum(d['module'] == m and not (d['internal'] or d['private']) for d in decl)} for m in sorted(mods)}
    assert all(d['compiled'] > 0 for d in counts.values())
    save(TAG + '-loader.json', loaded); save(TAG + '-canonical-census.json', census)
    save(TAG + '-declarations.json', decl); save(TAG + '-module-counts.json', counts)
    save(TAG + '-hashes-after.json', {p: sha(p) for p in tracked})
    v = {'pass': True, 'phase': 'STAGED_PREPARATORY_ONLY' if STAGED else 'FRESH_CANONICAL_PASS_DEFAULT_NATIVE_PENDING',
         'recorded_utc': utc(), 'staged_only': STAGED, 'canonical_writes_performed': not STAGED,
         'actual_canonical_filesystem_source_count': len(actual), 'fresh_whole_source_count': len(mods) + 1,
         'old_name_owner_count': len(prior), 'loaded_name_owner_count': len(census),
         'new_compiled_count': len(decl), 'module_counts': counts, 'entire_native_project_all_owned_axioms_and_safety_audited': True, 'all_owned_axiom_query_count': len(allax), 'axioms': sorted({a for d in decl for a in d['axioms']}),
         'known_deprecation_warning_count': 0, 'whole_sources_zero_diagnostics': True,
         'other_whole_sources_zero_diagnostics': True, 'old768_sources_native_artifacts_and18432_name_owners_unchanged': True,
         'actual_loader_count': len(loaded), 'tracked_hash_count': len(tracked), 'all_hashes_unchanged': True,
         'no_research_short_module_or_object_fallback': True, 'integrator_authored': [], 'original_bundle_preparer_authored': [],
         'integrator_peer_reviewed_targets': INTEGRATOR_PEER_REVIEWED, 'original_poincare_formalization_complete': False}
    save(TAG + '-verification.json', v)
    if not STAGED: save('integration-verification.json', v)
    progress(TAG + '_nine_plus_umbrella_verified', status='execution_blocked' if STAGED else 'verifying',
             canonical_writes_performed=not STAGED, staged_new_compiled=len(decl), staged_name_owner_count=len(census),
             known_deprecation_warning_count=0)
    print(TAG.upper(), 'PASS', len(actual), len(census), len(decl), flush=True)
except Exception:
    save(TAG + '-verification.json', {'pass': False, 'phase': TAG, 'error': traceback.format_exc(), 'runs': runs})
    raise
