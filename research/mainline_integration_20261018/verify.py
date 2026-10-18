"""Fresh full-source build of the promoted chain and actual canonical umbrella.

Previously built pinned dependencies are reused read-only in one isolated
module overlay. Old research module names and objects are not on LEAN_PATH.
The entire resulting canonical closure is axiom-audited, not rebuilt in full.
"""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess, sys, time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROJECT = ROOT / 'stable435/formal'
stamp = datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
EV = HERE / ('evidence-' + stamp)
OBJ = EV / 'objects'
OBJ.mkdir(parents=True)
cfg = json.loads((ROOT / 'research/parallel_codex/puncture_smoothing_foundation/environment.json').read_text())
TOOL = Path(cfg['tool'])
base = [Path(p) for p in cfg['LEAN_PATH'].split(':') if '/research/' not in p]
search = [PROJECT, ROOT / 'stable435/differential-geometry'] + [Path(p) for p in cfg['source_search_paths'] if '/research/' not in p]
spec = importlib.util.spec_from_file_location('parser', ROOT / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
promotion = json.loads((HERE / 'promotion.json').read_text())
FRESH = [r['module'] for r in promotion['modules']] + ['Poincare4D.Freedman.ConditionalReduction', 'Poincare4D']
assert len(FRESH) == 31
old_names = {r['original_module'] for r in promotion['modules']}

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def rel(p):
    return str(p.relative_to(ROOT))

def save(n, x):
    (EV / n).write_text(json.dumps(x, ensure_ascii=False, indent=2) + '\n')

def imports(p):
    out = []; pre = False
    for raw in parser.without_comments(p.read_text()).splitlines():
        s = raw.strip()
        if not s or s == 'module': continue
        if s == 'prelude': pre = True; continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', s)
        if not m: break
        out.extend(m[1].split())
    if not pre and 'Init' not in out: out.insert(0, 'Init')
    return out

resolved = {}; order = []; headers = {}
def visit(n):
    if n in resolved: return
    f = Path(*n.split('.')).with_suffix('.lean')
    p = next((b/f for b in search if (b/f).is_file()), None)
    assert p is not None, ('missing source', n)
    resolved[n] = p.resolve(); headers[n] = imports(p)
    for d in headers[n]: visit(d)
    order.append(n)

visit('Poincare4D')
visit('Lean.Util.CollectAxioms')
assert not (set(resolved) & old_names), 'Unpromoted research module entered the formal closure'
assert set(FRESH) <= set(resolved)
fresh_order = [n for n in order if n in FRESH]
all_canonical = {'Poincare4D.' + '.'.join(p.relative_to(PROJECT/'Poincare4D').with_suffix('').parts)
                 for p in (PROJECT/'Poincare4D').rglob('*.lean')}
assert all_canonical <= set(resolved), 'Canonical umbrella misses local mathematical source'

for r in promotion['modules']:
    assert sha(ROOT/r['original']) == r['original_sha256']
    assert sha(ROOT/r['source']) == r['source_sha256']
assert sha(PROJECT/'Poincare4D.lean') == promotion['umbrella_sha256']
baseline = json.loads((HERE/'canonical-before.json').read_text())
assert all(sha(ROOT/p) == h for p,h in baseline.items() if p != 'stable435/formal/Poincare4D.lean')
tracked = set(resolved.values()) | {ROOT/r['original'] for r in promotion['modules']}
tracked |= {Path(__file__).resolve(), HERE/'promotion.json', HERE/'integrate.py', TOOL}
links = {}; cache = {}
for n, p in resolved.items():
    if n in FRESH:
        assert not re.search(r'\b(sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', parser.without_comments(p.read_text())), n
        continue
    f = Path(*n.split('.')).with_suffix('.olean')
    logical = next((b/f for b in base if (b/f).is_file()), None)
    assert logical is not None, ('missing library object', n)
    physical = logical.resolve()
    artifacts = {physical}
    for pattern in [physical.name+'.*', physical.stem+'.ir*', physical.stem+'.ilean*']:
        artifacts.update(p.resolve() for p in physical.parent.glob(pattern) if p.is_file())
    dest = OBJ/f
    dest.parent.mkdir(parents=True, exist_ok=True)
    for a in artifacts:
        q = dest.parent/a.name
        q.symlink_to(a)
        links[rel(q)] = str(a)
    tracked.update(artifacts)
    cache[n] = dict(source=rel(p), object=rel(physical), artifacts=[rel(a) for a in sorted(artifacts)])
save('resolved-headers.json', {n:dict(source=rel(p), imports=headers[n]) for n,p in resolved.items()})
save('cache-reuse.json', cache)
save('overlay-before.json', links)
env = os.environ.copy()
env.pop('LEAN_SYSROOT', None); env.pop('LEAN_SRC_PATH', None)
env['LEAN_PATH'] = str(OBJ)
save('environment.json', dict(tool=str(TOOL), LEAN_PATH=str(OBJ), fresh_order=fresh_order,
                              canonical_module_count=len(all_canonical), excluded_research_modules=sorted(old_names)))
audit = EV/'MainlineAudit.lean'
audit.write_text('import Poincare4D\nimport Lean.Util.CollectAxioms\n\nopen Lean Elab Command in\nrun_cmd do\n'
    '  let env ← getEnv\n'
    '  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]\n'
    '  liftIO do\n'
    '    for m in env.header.moduleNames do\n'
    '      IO.println s!"LOAD\\t{m}\\t{← findOLean m}"\n'
    '  for (n, _) in env.constants.toList do\n'
    '    if let some idx := env.getModuleIdxFor? n then\n'
    '      let m := env.header.moduleNames[idx.toNat]!\n'
    '      if (`Poincare4D).isPrefixOf m then\n'
    '        let axs ← collectAxioms n\n'
    '        unless axs.all (allowed.contains ·) do\n'
    '          throwError "Nonstandard axiom at {n}: {axs}"\n'
    '        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"\n')
tracked.add(audit)
before = {rel(p):sha(p) for p in sorted(tracked)}
save('hashes-before.json', before)
runs = []
def run(stage, p, module=None):
    cmd = [str(TOOL), '-DmaxHeartbeats=8000000', '--root='+str(PROJECT if module else p.parent), str(p)]
    if module:
        obj = OBJ/Path(*module.split('.')).with_suffix('.olean')
        assert not obj.exists()
        obj.parent.mkdir(parents=True, exist_ok=True)
        cmd += ['-o', str(obj)]
    start = time.monotonic()
    q = subprocess.run(cmd, env=env, cwd=PROJECT, capture_output=True, text=True)
    log = q.stdout+q.stderr
    (EV/(stage+'.log')).write_text(log)
    runs.append(dict(stage=stage, command=cmd, exit_code=q.returncode,
                     diagnostic_bytes=len(log.encode()), warnings=log.count('warning:'),
                     seconds=round(time.monotonic()-start, 3)))
    save('runs.json', runs)
    print(stage, q.returncode, len(log.encode()), flush=True)
    if q.returncode:
        print(log, flush=True)
        raise SystemExit(q.returncode)
    return log

print('Fresh31; old canonical527 reused; whole umbrella and declaration audit.', flush=True)
for n in fresh_order: run(n, resolved[n], n)
log = run('MainlineAudit', audit)
declarations = []; loaded = {}
for line in log.splitlines():
    if line.startswith('LOAD\t'):
        _, n, p = line.split('\t'); loaded[n] = p
    elif line.startswith('DECL\t'):
        _, m, n, internal, private, axs = line.split('\t')
        declarations.append(dict(module=m, name=n, internal=internal, private=private, axioms=axs))
assert set(loaded) == set(resolved), (set(loaded)^set(resolved))
assert all(Path(p) == OBJ/Path(*n.split('.')).with_suffix('.olean') for n,p in loaded.items())
after = {rel(p):sha(p) for p in sorted(tracked)}
assert before == after
assert links == {rel(p):str(p.resolve()) for p in OBJ.rglob('*') if p.is_symlink()}
assert all(r['warnings']==0 for r in runs)
assert all(r['diagnostic_bytes']==0 for r in runs[:-1])
promoted_decls = [d for d in declarations if d['module'] in FRESH]
assert len(promoted_decls) == 319
save('compiled-declarations.json', declarations)
save('actual-loader-paths.json', loaded)
save('hashes-after.json', after)
save('verification.json', dict(pass_gate=True, fresh_source_count=31,
    promoted_mathematical_sources=29, canonical_module_count=len(all_canonical),
    promoted_declaration_count=len(promoted_decls), all_canonical_declaration_count=len(declarations),
    full_source_build_zero_diagnostics=True, unchanged_proof_bodies=True,
    all_sources_imported_by_canonical_entry=True, no_research_objects=True,
    no_nonstandard_axioms=True, tracked_inputs_unchanged=True,
    library_dependencies_rebuilt=False, source_review=promotion['source_review'],
    original_theorem_proved=False, smoothing_proved=False, proper_product_proved=False,
    toolchain=subprocess.check_output([str(TOOL),'--version'],text=True).strip(),
    recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat()))
(HERE/'LATEST_ATTEMPT').write_text(EV.name+'\n')
print('PASS: integrated canonical chain and all canonical declarations.', flush=True)
