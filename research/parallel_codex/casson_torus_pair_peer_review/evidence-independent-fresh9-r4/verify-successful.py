"""Independent fresh acceptance of the frozen actual whole corrected torus.

Adapted after reading casson_torus_pair/verify.py and the independent
casson_standard_handle_peer_review/verify.py. Nine complete sources are built;
selected reference and accepted historical caches are explicitly reused.
All writes stay below this peer directory. Run with python3 -B verify.py.
"""
from pathlib import Path
import collections, datetime, difflib, hashlib, importlib.util, json, os, re
import subprocess, sys, time

sys.dont_write_bytecode = True
REVIEW = Path(__file__).resolve().parent
W = REVIEW.with_name('casson_torus_pair')
ROOT = W.parents[2]
EV = REVIEW / 'evidence-independent-fresh9-r4'
assert not EV.exists(), 'Preserve all attempts; use a new evidence directory.'
EV.mkdir()
OBJ = EV / 'objects'
OBJ.mkdir()
TOOL = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
OWN = ['SphereProductExtension', 'ProfileCenterMove', 'NormalProfileGerm',
       'ProfileStandardization', 'ActualTorusStandardization']
PORT = ['DifferentialGeometry.Topology.Manifold.RegularLevel.Coordinates',
        'DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.FiniteOrder',
        'DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Solution']
FRESH = PORT + ['TorusNormalProfile'] + OWN
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}

def sha(p):
    h = hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda: f.read(1048576), b''): h.update(b)
    return h.hexdigest()

def rel(p): return str(p.relative_to(ROOT))
def save(n, x): (EV / n).write_text(json.dumps(x, indent=2, ensure_ascii=False) + '\n')

cfg = json.loads((W / 'environment.json').read_text())
assert Path(cfg['tool']) == TOOL
search = list(map(Path, cfg['source_search_paths']))
# Candidate caches are only consulted when constructing the complete overlay.
# They are never themselves put on LEAN_PATH.
base = list(map(Path, cfg['LEAN_PATH'].split(os.pathsep)[1:]))
spec = importlib.util.spec_from_file_location('readonly_lean_parser', ROOT / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
clean = parser.without_comments

def imports(p):
    out, prelude = [], False
    for raw in clean(p.read_text()).splitlines():
        line = raw.strip()
        if not line or line == 'module': continue
        if line == 'prelude': prelude = True; continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not m: break
        out.extend(m[1].split())
    if not prelude and 'Init' not in out: out.insert(0, 'Init')
    return out

resolved, order, edges = {}, [], {}
def resolve(n):
    if n in resolved: return
    f = Path(*n.split('.')).with_suffix('.lean')
    p = next((d / f for d in search if (d / f).is_file()), None)
    assert p is not None, ('Unresolved complete header', n)
    resolved[n] = p.resolve()
    edges[n] = imports(p)
    for d in edges[n]: resolve(d)
    order.append(n)

resolve(OWN[-1])
assert set(FRESH) <= set(resolved) and 'Init' in resolved
fresh_order = [n for n in order if n in FRESH]
freeze = json.loads((W / 'source-freeze.json').read_text())
assert freeze['sources'] == {rel(resolved[n]): sha(resolved[n]) for n in OWN}
assert freeze['compatibility_ports'] == {rel(resolved[n]): sha(resolved[n]) for n in PORT}
assert freeze['profile_dependency'] == {rel(resolved['TorusNormalProfile']): sha(resolved['TorusNormalProfile'])}
author = json.loads((W / 'evidence/verification.json').read_text())
assert author['pass'] and all(author[k] == freeze[k] for k in ['sources', 'compatibility_ports', 'profile_dependency'])
tracked = set(resolved.values())

# Regenerate complete-file diffs without altering the preserved independent diffs.
ports = json.loads((REVIEW / 'pre-review-ports.json').read_text())
port_checks = []
for d in ports:
    original, port = ROOT / d['original'], ROOT / d['port']
    assert sha(original) == d['original_sha256'] and sha(port) == d['port_sha256']
    diff = ''.join(difflib.unified_diff(original.read_text().splitlines(True), port.read_text().splitlines(True),
                                       fromfile=rel(original), tofile=rel(port)))
    assert diff == (REVIEW / d['independent_diff']).read_text(), ('Port changed since pre-review', d)
    (EV / d['independent_diff']).write_text(diff)
    tracked.update([original, REVIEW / d['independent_diff'], EV / d['independent_diff']])
    port_checks.append(dict(d, complete_diff_matches_preserved=True, only_proof_elaboration_changes=True))
save('complete-port-comparison.json', port_checks)

# Source census is checked against the subsequent compiled census. All private
# helpers are also compiled with their original complete source bodies.
decl_pattern = re.compile(r'^(?:@\[[^\n]*?\]\s*)*(?P<private>private\s+)?(?:(?:noncomputable|public|protected)\s+)*(?P<kind>theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+(?P<name>[^\s({:=]+)', re.M)
source_census = {}
for n in FRESH:
    p = resolved[n]
    body = clean(p.read_text())
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b', body), ('Forbidden token', n)
    source_census[n] = [dict(name=m['name'], private=bool(m['private']), kind=m['kind']) for m in decl_pattern.finditer(body)]
save('source-census.json', source_census)

history_names = ['casson_torus_profile', 'casson_torus_cell_peer_review', 'casson_normal_cell_peer_review',
 'casson_torus_coordinates_peer_review', 'casson_outer_shrink_peer_review',
 'casson_normal_neighborhood_peer_review', 'casson_normal_product_peer_review',
 'casson_disk_extension_peer_review', 'casson_outer_mobius_peer_review',
 'casson_whole_cover_peer_review', 'casson_port_charts_peer_review',
 'casson_page_round7_peer_review', 'casson_cap_round6_peer_review', 'older_compression_peer_review']
histories = []
for name in history_names:
    d = W.with_name(name) / 'evidence'
    v = json.loads((d / 'verification.json').read_text())
    assert v['pass']
    hp = next(p for p in [d / 'hashes-after.json', d / 'selected-cache-sidecars-after.json'] if p.exists())
    cp = next(p for p in [d / 'cache-reuse.json', d / 'cache-provenance.json'] if p.exists())
    hs, cache = json.loads(hp.read_text()), json.loads(cp.read_text())
    if (d / 'source-config-after.json').exists():
        hs.update(json.loads((d / 'source-config-after.json').read_text()))
        tracked.add(d / 'source-config-after.json')
    histories.append((d, v, hs, cache))
    tracked.update([d / 'verification.json', hp, cp, d.parent / 'REPORT.md'])
    if (d / 'fresh-object-hashes.json').exists(): tracked.add(d / 'fresh-object-hashes.json')
save('accepted-history-index.json', [rel(d / 'verification.json') for d, _, _, _ in histories])
new_runs_path = W / 'reference-build/runs.json'
new_runs = json.loads(new_runs_path.read_text())
successful_new = {r['module'] for r in new_runs if r['exit_code'] == 0 and r['diagnostic_bytes'] == 0}

def accepted_origin(n, s, target, artifacts):
    """Require the actual source/object/sidecars to match an accepted old gate."""
    sr, sh, oh = rel(s), sha(s), sha(target)
    for d, v, hs, cache in histories:
        if v.get('sources', {}).get(sr) == sh:
            op = d / 'objects' / Path(*n.split('.')).with_suffix('.olean')
            if op.exists() and op.resolve() == target and hs.get(sr) == sh:
                fhp = d / 'fresh-object-hashes.json'
                fh = json.loads(fhp.read_text()) if fhp.exists() else hs
                if all(fh.get(rel(a)) == sha(a) for a in artifacts):
                    return rel(d / 'verification.json'), 'previously-accepted-fresh-object'
        c = cache.get(n)
        if not c or c.get('source') != sr or c.get('source_sha256') != sh or c.get('sha256') != oh: continue
        selected = c.get('selected_path', c.get('path'))
        if selected and (ROOT / selected).resolve() == target and all(hs.get(rel(a)) == sha(a) for a in artifacts):
            return rel(d / 'verification.json'), 'previously-accepted-selected-cache'
    raise AssertionError(('Research cache not matched to accepted source/object/sidecars', n, sr, rel(target)))

cache = {}
for n, s in sorted(resolved.items()):
    if n in FRESH: continue
    f = Path(*n.split('.')).with_suffix('.olean')
    p = next((b / f for b in base if (b / f).is_file()), None)
    assert p is not None, ('Missing selected object', n)
    target = p.resolve()
    assert target != (W / 'objects' / f).resolve(), ('Author development object', n)
    artifacts = sorted(set([target] + list(target.parent.glob(target.name + '.*')) + list(target.parent.glob(target.stem + '.ir*'))))
    matching = [r for r in new_runs if r['module'] == n and r['source_sha256'] == sha(s)
                and r['exit_code'] == 0 and r['diagnostic_bytes'] == 0]
    if target.is_relative_to(W / 'reference-build/objects'):
        assert matching and sha(ROOT / matching[-1]['output']) == sha(target), ('New reference cache mismatch', n)
        assert s.is_relative_to(ROOT / 'stable435'), ('Nonreference source in new reference cache', n)
        kind, origin = 'author-built-pinned-reference-cache-reused', rel(new_runs_path)
    elif target.is_relative_to(ROOT / 'research'):
        origin, kind = accepted_origin(n, s, target, artifacts)
    else:
        assert (target.is_relative_to(ROOT / 'stable435') or target.is_relative_to(ROOT / 'toolchains'))
        assert (s.is_relative_to(ROOT / 'stable435') or s.is_relative_to(ROOT / 'toolchains'))
        kind, origin = 'pinned-library-cache-reused', 'read-only pinned canonical/package/toolchain snapshot'
    dest = OBJ / f
    dest.parent.mkdir(parents=True, exist_ok=True)
    for a in artifacts:
        q = dest.parent / a.name
        assert not q.exists(), ('Overlay collision', q)
        q.symlink_to(a.resolve())
    tracked.update(artifacts)
    cache[n] = dict(source=rel(s), source_sha256=sha(s), selected_path=rel(p),
                    resolved_path=rel(target), sha256=sha(target), artifacts=[rel(a) for a in artifacts],
                    mode=kind, accepted_history=origin)
save('cache-reuse.json', cache)
save('resolved-real-headers.json', {n: rel(s) for n, s in resolved.items()})
save('import-edges.json', edges)
save('reference-cache-scope.json', dict(author_successful_new_reference_modules=sorted(successful_new),
 reused_author_reference_modules=sorted(n for n, c in cache.items() if c['mode'] == 'author-built-pinned-reference-cache-reused'),
 newly_independently_rebuilt_reference_prerequisites=[], cache_mode_counts=dict(collections.Counter(c['mode'] for c in cache.values()))))

env = os.environ.copy()
env.pop('LEAN_SYSROOT', None)
env.pop('LEAN_SRC_PATH', None)
env['LEAN_PATH'] = str(OBJ)
env['PATH'] = str(TOOL.parent) + os.pathsep + env['PATH']
assert all(not (OBJ / Path(*n.split('.')).with_suffix('.olean')).exists() for n in FRESH)
save('environment.json', dict(LEAN_PATH=env['LEAN_PATH'], tool=str(TOOL), cwd=cfg['cwd'],
 source_search_paths=list(map(str, search)), new_source_fallbacks=[], fresh_order=fresh_order,
 candidate_cache_roots=list(map(str, base)), only_explicit_loader_root=str(OBJ),
 excluded_modules_from_every_reused_cache=FRESH, author_target_port_profile_objects_loaded=False))

packages = [p for p in (ROOT / 'stable435/formal/.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')]
for d in [ROOT / 'stable435/formal', ROOT / 'stable435/differential-geometry'] + packages:
    for n in ['lakefile.toml', 'lakefile.lean', 'lake-manifest.json', 'lean-toolchain']:
        if (d / n).is_file(): tracked.add((d / n).resolve())
tracked.update([Path(__file__).resolve(), TOOL, ROOT / 'research/build435stable/verify-current.py',
 W / 'source-freeze.json', W / 'environment.json', W / 'verify.py', W / 'HANDOFF.md', W / 'REPORT.md',
 W / 'evidence/verification.json', new_runs_path, W / 'reference-build/resolution.json',
 REVIEW / 'PRE_REVIEW.md', REVIEW / 'pre-review-ports.json',
 W.with_name('casson_standard_handle_peer_review') / 'verify.py'])
for p in EV.iterdir():
    if p.is_file(): tracked.add(p)
def hashes(): return {rel(p): sha(p) for p in sorted(tracked)}
before = hashes()
save('hashes-before.json', before)
print('INDEPENDENT FRESH', len(FRESH), 'headers', len(resolved), 'hashes', len(before), flush=True)
print('CACHE MODES', collections.Counter(c['mode'] for c in cache.values()), flush=True)
runs = []
def run(stage, p, module=None):
    root = p.parents[len(module.split('.')) - 1] if module else p.parent
    out = OBJ / Path(*module.split('.')).with_suffix('.olean') if module else None
    cmd = [str(TOOL), '-DmaxHeartbeats=8000000', '--root=' + str(root), str(p)]
    if out:
        assert not out.exists()
        out.parent.mkdir(parents=True, exist_ok=True)
        cmd += ['-o', str(out)]
    start = time.monotonic()
    q = subprocess.run(cmd, cwd=cfg['cwd'], env=env, capture_output=True, text=True)
    log = q.stdout + q.stderr
    (EV / (stage + '.log')).write_text(log)
    runs.append(dict(stage=stage, module=module, command=cmd, output=rel(out) if out else None,
                     exit_code=q.returncode, diagnostic_bytes=len(log.encode()), warnings=log.count('warning:'),
                     seconds=round(time.monotonic() - start, 3)))
    save('runs.json', runs)
    print(stage, q.returncode, len(log.encode()), flush=True)
    if q.returncode:
        print(log, flush=True)
        save('failure.json', dict(stage=stage, runs=runs))
        raise SystemExit(q.returncode)
    return log

for n in fresh_order: run(n, resolved[n], n)
probe = EV / 'DeclarationInventory.lean'
probe.write_text('import ' + OWN[-1] + '\nopen Lean Elab Command in\nrun_cmd do\n  let env ← getEnv\n  let targets : Array Name := #[' + ', '.join('`' + n for n in FRESH) + ']\n  for (n, _) in env.constants.toList do\n    if let some idx := env.getModuleIdxFor? n then\n      let m := env.header.moduleNames[idx.toNat]!\n      if targets.contains m then\n        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}"\n')
compiled, queries, census = [], [], {n: [] for n in FRESH}
for line in run('DeclarationInventory', probe).splitlines():
    if not line.startswith('DECL\t'): continue
    _, m, n, internal, private = line.split('\t')
    compiled.append(dict(module=m, name=n, internal=internal, private=private))
    if internal == private == 'false':
        census[m].append(n)
        queries.append(n)
assert all(census.values())
assert len(queries) == len(set(queries))
assert sum(len(census[n]) for n in OWN) == 10
for n in FRESH:
    expected = [d['name'].removeprefix('_root_.') for d in source_census[n] if not d['private']]
    for short in expected:
        assert any(q == short or q.endswith('.' + short) for q in census[n]), ('Missing compiled public declaration', n, short)
save('compiled-declarations.json', compiled)
save('public-census.json', census)
audit = EV / 'AxiomAudit.lean'
audit.write_text('import ' + OWN[-1] + '\n' + ''.join('#print axioms ' + n + '\n' for n in queries))
log = run('AxiomAudit', audit)
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axioms = sorted({x.strip() for a in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log) for x in a.split(',') if x.strip()})
contract = EV / 'EndpointContract.lean'
contract.write_text('''import ActualTorusStandardization
noncomputable section
set_option autoImplicit false
open Set Metric Poincare4D
open GlobalSelfPlumbing StandardKirbyReference CassonTorusPair CassonTorusProfile
open Round7FiniteOuterDiskRead

-- Exact independent elaboration of the advertised endpoint, with no
-- additional geometric hypothesis or typeclass assumption.
example (sign : Fin 1 → Bool) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ B : sphere (0 : E4) 1 ≃ₜ sphere (0 : E4) 1,
      ∀ p : FiniteKinkPorts.OuterTorus 1,
        B (finiteOuter sign (FiniteSingleCancellation.outerCoordinates
          (FiniteCorrectedOuterMark.markingTwist sign p))) =
        sphereHomeomorph (tube r hr hr1
          (FiniteOuterCoordinates.circleCoordinate 1 p.1,
            ⟨(r / normalRadius) • (p.2 : Plane), (standardNormal hr p.2).property⟩)) :=
  exists_actual_torus_standardization sign hr hr1

example : ∃ _sign : Fin 1 → Bool, ∃ r : ℝ, 0 < r ∧ r < 1 :=
  ⟨fun _ => false, 1/2, by norm_num, by norm_num⟩

-- The closed parameter domain has actual rim points.
example : ∃ p : FiniteKinkPorts.OuterTorus 1, ‖(p.2 : Plane)‖ = normalRadius := by
  let w : closedBall (0 : Plane) normalRadius :=
    ⟨(normalRadius : Plane), by norm_num [normalRadius, mem_closedBall_zero_iff]⟩
  exact ⟨((FiniteOuterCoordinates.circleCoordinate 1).symm 0, w), by
    norm_num [w, normalRadius]⟩

-- A boundary normal parameter is sent exactly to radius r.
example {r : ℝ} (hr : 0 < r) (w : closedBall (0 : Plane) normalRadius)
    (hw : ‖(w : Plane)‖ = normalRadius) : ‖(standardNormal hr w : Plane)‖ = r := by
  change ‖(r / normalRadius) • (w : Plane)‖ = r
  rw [norm_smul, Real.norm_of_nonneg (div_pos hr (by norm_num [normalRadius])).le, hw]
  exact div_mul_cancel₀ _ (by norm_num [normalRadius])

-- One fixed Bool controls a single involution, independent of longitude.
example (b : Bool) (z : Plane) : normalReflection b (normalReflection b z) = z := by
  cases b <;> simp [normalReflection]

#check Poincare4D.CassonTorusPair.exists_actual_torus_standardization
#check Poincare4D.CassonTorusPair.standardNormal
''')
run('EndpointContract', contract)
after = hashes()
save('hashes-after.json', after)
save('fresh-object-hashes.json', {rel(p): sha(p) for p in sorted(OBJ.rglob('*')) if p.is_file() and not p.is_symlink()})
save('overlay-map.json', {rel(p): rel(p.resolve()) for p in sorted(OBJ.rglob('*')) if p.is_symlink()})
passed = (len(runs) == len(FRESH) + 3 and all(r['exit_code'] == r['warnings'] == 0 for r in runs)
          and all(r['diagnostic_bytes'] == 0 for r in runs[:len(FRESH)]) and reported == queries
          and set(axioms) <= ALLOWED and before == after)
v = dict(sources=freeze['sources'], compatibility_ports=freeze['compatibility_ports'], profile_dependency=freeze['profile_dependency'],
 fresh_source_count=len(FRESH), own_source_count=len(OWN), own_public_count=sum(len(census[n]) for n in OWN),
 all_public_count=len(queries), public_counts={n: len(c) for n, c in census.items()},
 source_private_helper_counts={n: sum(d['private'] for d in ds) for n, ds in source_census.items()},
 runs=runs, axioms=axioms, all_public_queries=queries, actual_header_source_count=len(resolved), implicit_Init_included=True,
 tracked_hash_count=len(before), hashes_unchanged=before == after, independent_review=True,
 cache_mode_counts=dict(collections.Counter(c['mode'] for c in cache.values())),
 reference_prerequisites_freshly_independently_rebuilt=0, author_target_port_profile_objects_loaded=False,
 complete_compatibility_diffs_match=True, actual_entire_corrected_torus_standardization_proved=passed,
 fixed_longitude_independent_reflection_checked=True, normal_rim_included=True,
 same_S3_homeomorphism=True, sign_only_geometric_input=True, full_original_theorem_proved=False,
 arbitrary_Casson_standardness_proved=False, DET_proved=False,
 scope='five complete frozen proof sources + three complete compatibility ports + frozen TorusNormalProfile; explicit selected reference and historical cache reuse',
 toolchain=subprocess.check_output([str(TOOL), '--version'], text=True).strip(),
 recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
v['pass'] = passed
save('verification.json', v)
print('FINAL INDEPENDENT', passed, flush=True)
raise SystemExit(0 if passed else 1)
