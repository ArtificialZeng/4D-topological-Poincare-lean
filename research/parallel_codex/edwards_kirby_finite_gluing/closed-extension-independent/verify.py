"""Fresh whole-source and all-constant gate; only native prerequisites reused."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess, sys, time
sys.dont_write_bytecode = True
EV = Path(__file__).resolve().parent
W = EV.parent
ROOT = W.parents[2]
MOD = 'ClosedExtensionFamily'
OBJ = EV / 'objects'
OBJ.mkdir(exist_ok=False)
cfg = json.loads((EV / 'environment.json').read_text())
freeze = json.loads((W / 'closed-extension-source-freeze.json').read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel = lambda p: str(Path(p).relative_to(ROOT))
def save(n, d):
    (EV / n).write_text(json.dumps(d, indent=2) + '\n')
spec = importlib.util.spec_from_file_location('parser', ROOT / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
source = ROOT / freeze['sources'][MOD]['source']
assert sha(source) == freeze['sources'][MOD]['sha256']
assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b', parser.without_comments(source.read_text()))
search = list(map(Path, cfg['source_search_paths']))
paths = list(map(Path, cfg['LEAN_PATH'].split(':')))
assert paths[0] == OBJ
assert all('/research/' not in str(p) for p in paths[1:])
assert all(not (p / (MOD + '.olean')).exists() for p in paths[1:])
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
resolve(MOD)
save('real-headers.json', {n: rel(p) for n, p in resolved.items()})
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
p.write_text(''.join('import '+n+'\n' for n in imports(source)) + loader)
old = loaders(run('prior-loader', p))
assert set(old) == set(resolved) - {MOD}
assert all('/research/' not in v['resolved_path'] for v in old.values())
save('prior-loader.json', old)
tracked = set(resolved.values()) | {Path(cfg['tool']), Path(__file__).resolve(),
    W/'closed-extension-source-freeze.json', W/'closed-extension-environment.json', p,
    ROOT/'research/build435stable/verify-current.py'}
cache = {}
for n, d in old.items():
    q = Path(d['resolved_path'])
    artifacts = set([q, *q.parent.glob(q.name+'.*'), *q.parent.glob(q.stem+'.ir*'), *q.parent.glob(q.stem+'.ilean')])
    tracked.update(a.resolve() for a in artifacts)
    cache[n] = dict(source=rel(resolved[n]),source_sha256=sha(resolved[n]),**d,
                    artifacts=[rel(a) for a in sorted(artifacts)],
                    provenance='Existing native prerequisite reused read-only; not freshly rebuilt.')
for d in [ROOT/'stable435/formal', ROOT/'stable435/differential-geometry',
          *[x for x in (ROOT/'stable435/formal/.lake/packages').iterdir() if x.is_dir()]]:
    for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
        if (d/n).is_file(): tracked.add((d/n).resolve())
save('cache-reuse.json', cache)
hashes = lambda: {rel(p):sha(p) for p in sorted(tracked)}
# The actual all-owner query is frozen before compiling the target.
query_path = EV/'AllDeclarations.lean'
query_text = (W/'closed-extension-evidence/AllDeclarations.lean').read_text()
query_path.write_text(query_text)
author_v = W/'closed-extension-evidence/verification.json'
assert sha(author_v) == '5aa6b162d8d3991ac5a952894d62b94e8fa391c902edc91e3080ba344d749f54'
author = json.loads(author_v.read_text()); assert author['pass']
assert json.loads((W/'CLOSED_EXTENSION_FINAL_FREEZE.json').read_text())['files']['ClosedExtensionFamily.lean'] == sha(source)
for n,v in old.items():
    assert v == json.loads((W/'closed-extension-evidence/actual-loader.json').read_text())[n]
tracked.update([EV/'environment.json', query_path, author_v, W/'CLOSED_EXTENSION_FINAL_FREEZE.json', W/'CLOSED_EXTENSION_HANDOFF.md'])
before = hashes(); save('hashes-before.json', before)
run(MOD, source, OBJ/(MOD+'.olean'))
p = EV/'AllDeclarations.lean'
p.write_text('import '+MOD+'\n'+loader+'''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, info) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if env.header.moduleNames[i.toNat]! == `ClosedExtensionFamily then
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
assert Path(loaded[MOD]['resolved_path']) == OBJ/(MOD+'.olean')
rows = [line.split('\t')[1:] for line in log.splitlines() if line.startswith('DECL\t')]
assert len(rows) == 4
assert sorted(rows) == sorted(json.loads((W/'closed-extension-evidence/all-compiled-declarations.json').read_text()))
assert all('/research/' not in d['resolved_path'] for n,d in loaded.items() if n != MOD)
save('all-compiled-declarations.json', rows); save('actual-loader.json', loaded)
after = hashes(); save('hashes-after.json', after); assert before == after
v = dict(pass_=True, status='INDEPENDENT_FINAL_PASS', independent_mathematical_review=True, author_verification=False, reviewer_authored_targets=[], recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
         fresh_sources=1, whole_source_zero_diagnostics=True, compiled_declarations=len(rows),
         internal_count=sum(r[2]=='true' for r in rows), private_count=sum(r[3]=='true' for r in rows),
         allowed_axioms=['propext','Classical.choice','Quot.sound'], all_compiled_owners_audited=True,
         actual_loader_count=len(loaded), tracked_hash_count=len(before), hashes_unchanged=True,
         target_fallback_excluded=True, source_sha256=sha(source), tool=cfg['tool'], runs=runs,
         scope='Independent complete semantic review and fresh1/all4 audit. Joint identity extension of actual closed-carrier homeomorphism families only; source reparameterization and original handle gluing are separate consumers.',
         original_poincare_complete=False)
v['pass'] = v.pop('pass_'); save('verification.json', v)
print('PASS',len(rows),len(loaded),len(before),flush=True)
