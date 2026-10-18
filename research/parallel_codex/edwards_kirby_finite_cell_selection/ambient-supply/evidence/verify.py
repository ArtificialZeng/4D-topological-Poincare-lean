"""Author fresh source gate; prerequisite objects are reused with exact identities."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess, sys, time

sys.dont_write_bytecode = True
EV = Path(__file__).resolve().parent
W = EV.parent
ROOT = W.parents[3]
OBJ = EV / 'objects'
OBJ.mkdir(exist_ok=False)
# Merge the exact reference namespace without any AmbientCellSelection fallback.
for a in (W/'objects/DifferentialGeometry').rglob('*'):
    if a.is_file():
        q = OBJ/a.relative_to(W/'objects')
        q.parent.mkdir(parents=True, exist_ok=True)
        q.symlink_to(a.resolve())
cfg = json.loads((EV / 'environment.json').read_text())
freeze = json.loads((W / 'SOURCE_FREEZE.json').read_text())
mods = list(freeze['sources'])
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel = lambda p: str(Path(p).relative_to(ROOT))

def save(n, d):
    (EV / n).write_text(json.dumps(d, indent=2) + '\n')

spec = importlib.util.spec_from_file_location('parser', ROOT / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
search = list(map(Path, cfg['source_search_paths']))
paths = list(map(Path, cfg['LEAN_PATH'].split(':')))
assert paths[0] == OBJ
assert not any('development' in str(p) for p in paths)
for m, d in freeze['sources'].items():
    source = ROOT / d['source']
    assert sha(source) == d['sha256']
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by)\b',
                         parser.without_comments(source.read_text()))
    assert all(not (p / (m + '.olean')).exists() for p in paths[1:])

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
    p = next((p / f for p in search if (p / f).is_file()), None)
    assert p, ('missing source', n)
    resolved[n] = p.resolve()
    for d in imports(p): resolve(d)

for m in mods: resolve(m)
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
               output_bytes=len(log.encode()), seconds=time.monotonic()-start)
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

prior_names = sorted({n for m in mods for n in imports(resolved[m]) if n not in mods})
p = EV / 'PriorLoader.lean'
p.write_text(''.join('import '+n+'\n' for n in prior_names) + loader)
old = loaders(run('prior-loader', p))
assert set(old) == set(resolved) - set(mods)
accepted = json.loads((W/'actual-loader.json').read_text())
accepted.update(json.loads((W.parent/'evidence/actual-loader.json').read_text()))
reused = []
for n, d in old.items():
    if n in accepted:
        a = accepted[n]
        ap = Path(a.get('resolved_path', a.get('path', a.get('selected_path', ''))))
        assert ap.resolve() == Path(d['resolved_path']), (n, ap, d)
        assert a.get('sha256',a.get('object_sha256')) == d['sha256'], n
        reused.append(n)
    else:
        assert '/research/' not in d['resolved_path'], ('additional research object', n)
save('prior-loader.json', old)
tracked = set(resolved.values()) | {Path(cfg['tool']), Path(__file__).resolve(),
    W/'SOURCE_FREEZE.json', EV/'environment.json', EV/'AllDeclarations.lean', p,
    ROOT/'research/build435stable/verify-current.py'}
cache = {}
for n, d in old.items():
    q = Path(d['resolved_path'])
    artifacts = set([q, *q.parent.glob(q.name+'.*'), *q.parent.glob(q.stem+'.ir*'), *q.parent.glob(q.stem+'.ilean')])
    tracked.update(a.resolve() for a in artifacts)
    cache[n] = dict(source=rel(resolved[n]),source_sha256=sha(resolved[n]),**d,
                    artifacts=[rel(a) for a in sorted(artifacts)],
                    accepted_reference_identity=n in reused,
                    provenance='Existing native/accepted reference prerequisite reused read-only; not freshly rebuilt.')
for d in [ROOT/'stable435/formal', ROOT/'stable435/differential-geometry',
          *[x for x in (ROOT/'stable435/formal/.lake/packages').iterdir() if x.is_dir()]]:
    for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
        if (d/n).is_file(): tracked.add((d/n).resolve())
for d in [W, W.parent, W.parent/'evidence', W.parent/'reference-build']:
    for n in ['root-acceptance.json','verification.json','FINAL_FREEZE.json','FINAL_REVIEW_FREEZE.json','REPORT.md','actual-loader.json']:
        if (d/n).is_file(): tracked.add((d/n).resolve())
save('cache-reuse.json', cache)
hashes = lambda: {rel(p):sha(p) for p in sorted(tracked)}
before=hashes();save('hashes-before.json',before)
for m in mods: run(m,resolved[m],OBJ/(m+'.olean'))
log=run('all-declarations',EV/'AllDeclarations.lean')
loaded=loaders(log)
assert set(loaded)==set(resolved)
assert all(loaded[n]==v for n,v in old.items())
assert all(Path(loaded[m]['resolved_path'])==OBJ/(m+'.olean') for m in mods)
rows=[line.split('\t')[1:] for line in log.splitlines() if line.startswith('DECL\t')]
assert rows and set(r[0] for r in rows)==set(mods)
save('all-compiled-declarations.json',rows);save('actual-loader.json',loaded)
after=hashes();save('hashes-after.json',after);assert before==after
v=dict(status='AUTHOR_FINAL_PASS',independent_mathematical_review=False,author_verification=True,
       recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),fresh_sources=len(mods),
       whole_source_zero_diagnostics=True,compiled_declarations=len(rows),
       module_counts={m:sum(r[0]==m for r in rows) for m in mods},
       internal_count=sum(r[2]=='true' for r in rows),private_count=sum(r[3]=='true' for r in rows),
       allowed_axioms=['propext','Classical.choice','Quot.sound'],all_compiled_owners_audited=True,
       actual_loader_count=len(loaded),accepted_reference_identity_reuse=len(reused),
       additional_native_modules=len(old)-len(reused),tracked_hash_count=len(before),hashes_unchanged=True,
       target_fallback_excluded=True,tool=cfg['tool'],runs=runs,
       scope='Author fresh ambient compact-set supply: actual finite PL4 ball from compact C, selected interior nonboundary faces/card1..5 and genuine singleton0 nonempty witness. Root FiniteCellSelection author prerequisite reused read-only, not independently audited here. Does not prove actual deformation, smoothing or Poincare.',
       original_poincare_complete=False)
v['pass']=True;save('verification.json',v)
print('PASS',len(rows),len(loaded),len(before),flush=True)
