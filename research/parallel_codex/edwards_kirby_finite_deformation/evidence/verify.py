"""Fresh whole-source and all-constant gate; only native prerequisites reused."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess, sys, time
sys.dont_write_bytecode = True
EV = Path(__file__).resolve().parent
W = EV.parent
ROOT = W.parents[2]
MODS = ['UniformHandleLocalOperator', 'FiniteCompactDeformation']
OBJ = EV / 'objects'
OBJ.mkdir(exist_ok=False)
cfg = json.loads((W / 'environment.json').read_text())
freeze = json.loads((W / 'AUTHOR_GATE_SOURCE_FREEZE.json').read_text())
locks = json.loads((W/'accepted-input-locks.json').read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel = lambda p: str(Path(p).relative_to(ROOT))
for f,h in locks.items(): assert sha(ROOT/f)==h, ('accepted input changed',f)
def save(n, d):
    (EV / n).write_text(json.dumps(d, indent=2) + '\n')
spec = importlib.util.spec_from_file_location('parser', ROOT / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
sources = {m: ROOT / freeze['sources'][m]['source'] for m in MODS}
for m, source in sources.items():
    assert sha(source) == freeze['sources'][m]['sha256']
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b', parser.without_comments(source.read_text()))
search = list(map(Path, cfg['source_search_paths']))
paths = list(map(Path, cfg['LEAN_PATH'].split(':')))
assert paths[0] == OBJ
assert all(not (p / (m + '.olean')).exists() for p in paths[1:] for m in MODS)
env = os.environ.copy()
env.pop('LEAN_SYSROOT', None)
env.pop('LEAN_SRC_PATH', None)
env['LEAN_PATH'] = cfg['LEAN_PATH']
resolved = {}
def imports(p):
    out = []; prelude = False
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
    s = next((p / f for p in search if (p / f).is_file()), None)
    assert s, ('missing source', n)
    resolved[n] = s.resolve()
    for d in imports(s): resolve(d)
for m in MODS: resolve(m)
save('real-headers.json', {n: rel(p) for n, p in resolved.items()})
# Per-file namespace union, restricted to the actual recursive import closure.
# A module and its runtime/private/server sidecars all come from the same
# accepted resolved primary object, never a lower-priority stale sidecar.
overlay = {}
for n in sorted(resolved):
    if not n.startswith('DifferentialGeometry.'): continue
    f = Path(*n.split('.')).with_suffix('.olean')
    q = next((p/f for p in paths[1:] if (p/f).is_file()), None)
    assert q, ('missing accepted reference object',n)
    actual = q.resolve()
    family = {actual, *actual.parent.glob(actual.name+'.*'),
        *actual.parent.glob(actual.stem+'.ir*'), *actual.parent.glob(actual.stem+'.ilean*')}
    for artifact in sorted(family):
        if not artifact.is_file(): continue
        dest = OBJ/f.parent/artifact.name
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.symlink_to(artifact.resolve())
        overlay[str(dest)] = dict(module=n, target=str(artifact.resolve()),sha256=sha(artifact))
save('namespace-overlay.json',overlay)
def check_overlay():
    for dest,d in overlay.items():
        q=Path(dest)
        assert q.is_symlink() and str(q.resolve())==d['target'] and sha(q)==d['sha256'], ('overlay changed',dest)
check_overlay()
runs = []
def run(stage, p, output=None):
    cmd = [cfg['tool'], '-DautoImplicit=false', '--root=' + str(p.parent), str(p)]
    if output: cmd += ['-o', str(output)]
    start = time.monotonic()
    q = subprocess.run(cmd, cwd=cfg['cwd'], env=env, capture_output=True, text=True)
    log = q.stdout + q.stderr
    (EV / (stage + '.log')).write_text(log)
    row = dict(stage=stage, command=cmd, exit_code=q.returncode,
               diagnostic_bytes=len(log.encode()), seconds=time.monotonic()-start)
    if output and q.returncode == 0: row.update(output=rel(output), object_sha256=sha(output))
    runs.append(row); save('runs.json', runs)
    print(stage, q.returncode, len(log.encode()), flush=True)
    assert q.returncode == 0 and 'warning:' not in log and 'error:' not in log, log
    if output: assert not log
    return log
loader = '''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
def loaders(log):
    return {v[1]:dict(selected_path=v[2],resolved_path=str(Path(v[2]).resolve()),sha256=sha(v[2]))
            for line in log.splitlines() if (v:=line.split('\t'))[0]=='LOAD'}
p = EV / 'PriorLoader.lean'
prior_imports = list(dict.fromkeys(n for s in sources.values() for n in imports(s) if n not in MODS))
p.write_text(''.join('import '+n+'\n' for n in prior_imports) + loader)
old = loaders(run('prior-loader', p))
assert set(old) == set(resolved) - set(MODS)
accepted_research = [Path(p).resolve() for p in cfg['accepted_research_object_roots']]
assert all('/research/' not in v['resolved_path'] or any(Path(v['resolved_path']).is_relative_to(p) for p in accepted_research) for v in old.values())
uniform = json.loads((ROOT/'research/parallel_codex/edwards_kirby_uniform_handle_step/SOURCE_FREEZE.json').read_text())['source_order']
for m in uniform:
    assert Path(old[m]['resolved_path']).parent == ROOT/'research/terminal_codex_wave_20261018/periodic_lift/resume-012/objects', ('uniform prerequisite not peer',m,old[m])
assert Path(old['LocalDeformationComposition']['resolved_path']).parent == ROOT/'research/terminal_codex_wave_20261018/periodic_lift/resume-011/objects'
save('prior-loader.json', old)
tracked = set(resolved.values()) | {Path(cfg['tool']), Path(__file__).resolve(),
    W/'AUTHOR_GATE_SOURCE_FREEZE.json', W/'environment.json', p,
    ROOT/'research/build435stable/verify-current.py'}
tracked.add(W/'accepted-input-locks.json')
tracked.add(EV/'namespace-overlay.json')
tracked.update(Path(d['target']) for d in overlay.values())
tracked.update(ROOT/f for f in locks)
cache = {}
for n, d in old.items():
    q = Path(d['resolved_path'])
    artifacts = set([q, *q.parent.glob(q.name+'.*'), *q.parent.glob(q.stem+'.ir*'), *q.parent.glob(q.stem+'.ilean')])
    tracked.update(a.resolve() for a in artifacts)
    cache[n] = dict(source=rel(resolved[n]),source_sha256=sha(resolved[n]),**d,
                    artifacts=[rel(a) for a in sorted(artifacts)],
                    provenance=('Accepted research peer object reused read-only; roles may include earlier authorship.' if '/research/' in str(q) else 'Existing canonical/package/reference prerequisite reused read-only; not freshly rebuilt.'))
for d in [ROOT/'stable435/formal', ROOT/'stable435/differential-geometry',
          *[x for x in (ROOT/'stable435/formal/.lake/packages').iterdir() if x.is_dir()]]:
    for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
        if (d/n).is_file(): tracked.add((d/n).resolve())
save('cache-reuse.json', cache)
hashes = lambda: {rel(p):sha(p) for p in sorted(tracked)}
before = hashes(); save('hashes-before.json', before)
for m, source in sources.items():
    run(m, source, OBJ/(m+'.olean'))
p = EV/'AllDeclarations.lean'
names = ', '.join('`' + m for m in MODS)
p.write_text(''.join('import '+m+'\n' for m in MODS)+loader+'''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[''' + names + ''']
  for (n, info) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if targets.contains env.header.moduleNames[i.toNat]! then
        if info.isAxiom then throwError "Own axiom {n}"
        if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL\\t{env.header.moduleNames[i.toNat]!}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
''')
log = run('all-declarations', p)
loaded = loaders(log)
assert set(loaded) == set(resolved)
assert all(loaded[n] == d for n,d in old.items())
assert all(Path(loaded[m]['resolved_path']) == OBJ/(m+'.olean') for m in MODS)
rows = [line.split('\t')[1:] for line in log.splitlines() if line.startswith('DECL\t')]
assert len(rows) >= 2
save('all-compiled-declarations.json', rows); save('actual-loader.json', loaded)
check_overlay()
after = hashes(); save('hashes-after.json', after); assert before == after
v = dict(pass_=True, status='ROOT_AUTHOR_MECHANICAL_FINAL_PASS', recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
         fresh_sources=len(MODS), whole_source_zero_diagnostics=True, compiled_declarations=len(rows),
         verification_role='AUTHOR mechanical integration only; not independent semantic review',
         mathematical_authors={'UniformHandleLocalOperator':'geometry_replacement','FiniteCompactDeformation':'root'},
         mathematical_source_edit_by_mechanical_verifier=False,
         internal_count=sum(r[2]=='true' for r in rows), private_count=sum(r[3]=='true' for r in rows),
         allowed_axioms=['propext','Classical.choice','Quot.sound'], all_compiled_owners_audited=True,
         actual_loader_count=len(loaded), tracked_hash_count=len(before), hashes_unchanged=True,
         target_fallback_excluded=True,
         namespace_union='per-file same-primary-object families for every actual imported DifferentialGeometry module',
         namespace_union_link_count=len(overlay), namespace_union_unchanged=True,
         preserved_failed_attempt='attempt-001-partial-namespace: prior loader missing physical-prefix Homeomorph/Alexander; no target compiled',
         source_sha256={m:sha(s) for m,s in sources.items()}, tool=cfg['tool'], runs=runs,
         scope='AUTHOR mechanical integration gate: actual wrapper plus root FiniteCompactDeformation; target mathematical authors geometry_replacement and root respectively. Mechanical verifier does not claim independent semantic review. Accepted physical44/selection4/uniform15/composition prerequisites reused read-only; exact original compact-deformation source is not edited. No Lashof/S2/Poincare completion claimed.',
         original_poincare_complete=False)
v['pass'] = v.pop('pass_'); save('verification.json', v)
print('PASS',len(rows),len(loaded),len(before),flush=True)
