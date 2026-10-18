"""Independent fresh4 gate. Writes only in this review directory.

Mechanical plumbing is adapted from the frozen author gate; source semantics
and accepted source/cache comparisons are independently checked here.
"""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess, sys, time

sys.dont_write_bytecode = True
W = Path(__file__).resolve().parent
BASE = W.parent
ROOT = W.parents[3]
EV = W / 'evidence'
EV.mkdir(exist_ok=False)
OBJ = EV / 'objects'
OBJ.mkdir(exist_ok=False)
assert not list(OBJ.iterdir())
LOCK = json.loads((W / 'INPUT_LOCK.json').read_text())
SF = json.loads((W / 'SOURCE_FREEZE.json').read_text())
MODS = list(SF['sources'])
assert MODS == ['FiniteCellSelection', 'RelativeFaceOrder', 'OrderedCellProtection', 'AmbientCellSelection']
PEER = ROOT / 'research/terminal_codex_wave_20261018/parametric_compactification/resume-011'
REF = BASE / 'reference-build'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel = lambda p: str(Path(p).relative_to(ROOT))
full = lambda p: Path(p) if Path(p).is_absolute() else ROOT / p
def save(n, d):
    (EV / n).write_text(json.dumps(d, indent=2, ensure_ascii=False) + '\n')

for group in ['control_files', 'prior_frozen_regular_artifacts']:
    for p, h in LOCK[group].items():
        assert sha(full(p)) == h, (group, p)

upstream = json.loads((BASE / 'ambient-supply/evidence/environment.json').read_text())
native_candidates = [Path(p) for p in upstream['LEAN_PATH'].split(':') if '/research/' not in p]
native_paths = [p for p in native_candidates if p.is_dir()]
ignored_nonexistent_native_paths = [str(p) for p in native_candidates if not p.is_dir()]
assert native_paths
paths = [OBJ, *native_paths]
cfg = dict(tool=upstream['tool'], cwd=upstream['cwd'],
    LEAN_PATH=':'.join(map(str, paths)),
    source_search_paths=[str(BASE / 'ambient-supply'), str(BASE),
        *[p for p in upstream['source_search_paths'] if '/research/' not in p]],
    scope='Independent nonauthor fresh4/all-owned review; only explicitly accepted old reference/native objects reused read-only.',
    all_four_author_target_prefixes_excluded=True,
    ignored_nonexistent_inherited_native_paths=ignored_nonexistent_native_paths,
    native_namespace_overlay='Only accepted DifferentialGeometry files are linked into the initially empty fresh prefix.')
save('environment.json', cfg)
env = os.environ.copy()
env.pop('LEAN_SYSROOT', None)
env.pop('LEAN_SRC_PATH', None)
env['LEAN_PATH'] = cfg['LEAN_PATH']
version = subprocess.run([cfg['tool'], '--version'], capture_output=True, text=True, env=env)
version_log = version.stdout + version.stderr
(EV / 'compiler-version.log').write_text(version_log)
assert version.returncode == 0
assert version_log.strip() == 'Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'

spec = importlib.util.spec_from_file_location('parser', ROOT / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
search = list(map(Path, cfg['source_search_paths']))
resolved = {}
def imports(p):
    out = []
    prelude = False
    for line in parser.without_comments(p.read_text()).splitlines():
        line = line.strip()
        if not line or line == 'module': continue
        if line == 'prelude': prelude = True; continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not m: break
        out.extend(m[1].split())
    if not prelude and 'Init' not in out: out.insert(0, 'Init')
    return out
def resolve(n):
    if n in resolved: return
    f = Path(*n.split('.')).with_suffix('.lean')
    p = next((p/f for p in search if (p/f).is_file()), None)
    assert p is not None, ('missing source', n)
    resolved[n] = p.resolve()
    for d in imports(p): resolve(d)
for m, d in SF['sources'].items():
    source = full(d['source'])
    assert sha(source) == d['sha256'], m
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b',
                         parser.without_comments(source.read_text())), m
    f = Path(*m.split('.')).with_suffix('.olean')
    assert not (OBJ/f).exists()
    assert all(not (p/f).exists() for p in paths[1:]), ('target fallback', m)
    resolve(m)
    assert resolved[m] == source.resolve(), m
assert not any('finite_deformation' in str(p) for p in resolved.values())
save('real-headers.json', {n:rel(p) for n,p in resolved.items()})

# Validate every expected old source and object against ROOT_ACCEPTED peer011,
# except the one separately ROOT_ACCEPTED StarSubdivision object. A different
# object path is permitted only with the exact accepted source and object hash.
peer_loader = json.loads((PEER/'evidence/actual-loader.json').read_text())
peer_cache = json.loads((PEER/'evidence/cache-reuse.json').read_text())
peer_sources = json.loads((PEER/'SOURCE_FREEZE.json').read_text())['sources']
star = 'DifferentialGeometry.Topology.PiecewiseLinear.StarSubdivision'
star_source = json.loads((REF/'fresh-reference-list.json').read_text())[0]
star_loaded = json.loads((REF/'actual-loader.json').read_text())[star]
expected = {}
overlay = {}
for n, source in resolved.items():
    if n in MODS: continue
    if n == star:
        accepted_source_sha = star_source['source_sha256']
        d = star_loaded
        provenance = 'ROOT_ACCEPTED_REFERENCE_STAR_SUBDIVISION'
    else:
        assert n in peer_loader, ('no accepted old object', n)
        d = peer_loader[n]
        if n in peer_sources:
            accepted_source_sha = peer_sources[n]['sha256']
            provenance = 'ROOT_ACCEPTED peer011 fresh reference source/object (old reviewer author role disclosed)'
        else:
            assert n in peer_cache, ('no accepted source identity', n)
            accepted_source_sha = peer_cache[n]['source_sha256']
            provenance = 'ROOT_ACCEPTED peer011 native source/object; underlying canonical750 receipt'
    assert sha(source) == accepted_source_sha, ('accepted source mismatch', n)
    q = Path(d.get('resolved_path', d.get('path', d.get('selected_path', '')))).resolve()
    h = d.get('sha256', d.get('object_sha256'))
    assert q.is_file() and sha(q) == h, ('accepted object mismatch', n)
    expected[n] = dict(source=rel(source), source_sha256=accepted_source_sha,
        accepted_object=str(q), accepted_object_sha256=h, provenance=provenance)
    if n.startswith('DifferentialGeometry.'):
        f = Path(*n.split('.')).with_suffix('.olean')
        family = {q, *q.parent.glob(q.name+'.*'), *q.parent.glob(q.stem+'.ir*'), *q.parent.glob(q.stem+'.ilean')}
        for a in sorted(family):
            if not a.is_file(): continue
            dest = OBJ/f.parent/a.name
            dest.parent.mkdir(parents=True, exist_ok=True)
            if dest.exists():
                assert dest.is_symlink() and dest.resolve() == a.resolve(), dest
            else: dest.symlink_to(a.resolve())
            overlay[str(dest.relative_to(W))] = dict(target=str(a.resolve()), sha256=sha(a))
save('accepted-prerequisite-match.json', expected)
save('native-reference-overlay.json', overlay)
assert not any((OBJ/(m+'.olean')).exists() for m in MODS)

runs = []
def run(stage, p, output=None):
    cmd = [cfg['tool'], '-DautoImplicit=false', '--root='+str(p.parent), str(p)]
    if output: cmd += ['-o', str(output)]
    start = time.monotonic()
    q = subprocess.run(cmd, cwd=cfg['cwd'], env=env, capture_output=True, text=True)
    log = q.stdout + q.stderr
    (EV/(stage+'.log')).write_text(log)
    row = dict(stage=stage, command=cmd, exit_code=q.returncode,
        output_bytes=len(log.encode()), warning_count=len(re.findall(r'\bwarning:',log)),
        seconds=time.monotonic()-start)
    if output and q.returncode == 0:
        row.update(output=rel(output), object_sha256=sha(output))
    runs.append(row); save('runs.json',runs)
    print(stage,q.returncode,len(log.encode()),flush=True)
    assert q.returncode == 0 and 'warning:' not in log and 'error:' not in log, log
    if output: assert not log, log
    return log
loader = '''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
def loaders(log):
    out = {}
    for line in log.splitlines():
        v = line.split('\t')
        if v[0] != 'LOAD': continue
        assert len(v) == 3 and v[1] not in out, v
        out[v[1]] = dict(selected_path=v[2], resolved_path=str(Path(v[2]).resolve()),sha256=sha(v[2]))
    return out
prior_names = sorted({n for m in MODS for n in imports(resolved[m]) if n not in MODS})
prior_probe = EV/'PriorLoader.lean'
prior_probe.write_text(''.join('import '+n+'\n' for n in prior_names)+loader)
old = loaders(run('prior-loader',prior_probe))
assert set(old) == set(resolved)-set(MODS)
for n,d in old.items():
    a = expected[n]
    assert d['sha256'] == a['accepted_object_sha256'], ('actual accepted object hash',n)
    assert Path(d['resolved_path']) == Path(a['accepted_object']), ('actual accepted object path',n)
save('prior-loader.json',old)

all_probe = EV/'AllDeclarations.lean'
all_probe.write_text(''.join('import '+m+'\n' for m in MODS)+loader+'''
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`FiniteCellSelection, `RelativeFaceOrder, `OrderedCellProtection, `AmbientCellSelection]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, info) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if owned.contains env.header.moduleNames[i.toNat]! then
        if info.isAxiom then throwError "Own axiom {n}"
        if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\\t{env.header.moduleNames[i.toNat]!}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
''')
tracked = set(resolved.values()) | {Path(cfg['tool']),Path(__file__).resolve(),
    W/'INPUT_LOCK.json',W/'SOURCE_FREEZE.json',EV/'environment.json',EV/'compiler-version.log',
    prior_probe,all_probe,ROOT/'research/build435stable/verify-current.py'}
for group in ['control_files','prior_frozen_regular_artifacts']:
    tracked.update(full(p).resolve() for p in LOCK[group])
cache = {}
for n,d in old.items():
    q = Path(d['resolved_path'])
    family = {q,*q.parent.glob(q.name+'.*'),*q.parent.glob(q.stem+'.ir*'),*q.parent.glob(q.stem+'.ilean')}
    family = {a.resolve() for a in family if a.is_file()}
    tracked.update(family)
    cache[n] = dict(**expected[n],**d,artifacts={rel(a):sha(a) for a in sorted(family)},
        freshly_rebuilt_in_this_review=False)
for d in [ROOT/'stable435/formal',ROOT/'stable435/differential-geometry',
        *[p for p in (ROOT/'stable435/formal/.lake/packages').iterdir() if p.is_dir()]]:
    for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
        if (d/n).is_file():tracked.add((d/n).resolve())
save('cache-reuse.json',cache)
hashes = lambda:{rel(p):sha(p) for p in sorted(tracked)}
before = hashes();save('hashes-before.json',before)
save('build-order.json',MODS)
for m in MODS:run(m,resolved[m],OBJ/(m+'.olean'))
log = run('all-declarations',all_probe)
loaded = loaders(log)
assert set(loaded) == set(resolved)
assert all(loaded[n]==d for n,d in old.items())
for m in MODS:
    q = OBJ/(m+'.olean')
    assert q.is_file() and not q.is_symlink()
    assert Path(loaded[m]['selected_path']) == q and Path(loaded[m]['resolved_path']) == q
rows = [line.split('\t')[1:] for line in log.splitlines() if line.startswith('DECL\t')]
assert rows and set(r[0] for r in rows) == set(MODS)
assert len({r[1] for r in rows}) == len(rows)
save('all-compiled-declarations.json',rows);save('actual-loader.json',loaded)
for n,d in overlay.items():
    q = W/n
    assert q.is_symlink() and str(q.resolve()) == d['target'] and sha(q) == d['sha256']
after = hashes();save('hashes-after.json',after);assert before == after
v = dict(status='INDEPENDENT_FRESH_GATE_PASS',pass_=True,
    independent_verification=True,author_verification=False,reviewer_authored_targets=[],
    recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    fresh_whole_sources=len(MODS),whole_source_zero_diagnostics=True,
    compiled_declarations=len(rows),module_counts={m:sum(r[0]==m for r in rows) for m in MODS},
    internal_count=sum(r[2]=='true' for r in rows),private_count=sum(r[3]=='true' for r in rows),
    public_count=sum(r[2]=='false' and r[3]=='false' for r in rows),
    allowed_axioms=['propext','Classical.choice','Quot.sound'],all_compiled_private_generated_owners_audited=True,
    unsafe_partial_implemented_by_and_own_axioms_rejected=True,
    actual_loader_count=len(loaded),recursive_headers_actual_loader_exact_set_match=True,
    accepted_reference_native_reused=len(old),accepted_old_pair_source_object_exact_match=len(old)-1,
    accepted_star_source_object_exact_match=True,reference_namespace_file_symlink_count=len(overlay),
    fresh_regular_objects=len(MODS),initial_target_object_directory_empty=True,
    tracked_hash_count=len(before),hashes_unchanged=True,
    prior_frozen_regular_artifacts_checked=len(LOCK['prior_frozen_regular_artifacts']),
    all_author_target_and_development_fallback_excluded=True,
    source_freeze_sha256=sha(W/'SOURCE_FREEZE.json'),toolchain=version_log.strip(),runs=runs,
    inherited_old_reference_author_role_disclosed=True,old_native_or_reference_closure_rebuilt=False,
    root_acceptance_performed=False,canonical_integration_performed=False,default_Lake_build_performed=False,
    finite_deformation_proved_here=False,original_poincare_complete=False,
    scope='Independent whole-source finite cell selection, actual ambient PL4-ball supply, exact relative face order, and cumulative closed protected whole-cell carriers. No expanded-chart/deformation premise is imported.')
v['pass'] = v.pop('pass_')
save('verification.json',v)
print('PASS',len(rows),len(loaded),len(before),flush=True)
