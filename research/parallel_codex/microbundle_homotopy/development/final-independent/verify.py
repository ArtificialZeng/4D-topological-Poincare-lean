"""Fresh complete frozen 18-module integration, mechanically independent prefixes.

The verifier has mixed source authorship and is NOT an independent mathematical
review of every source. Old native/canonical/reference caches are reused and
their actual loader paths recorded; no old-library rebuild or 50k-artifact hash
scan is claimed.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time, traceback

EV = Path(__file__).resolve().parent
W = EV.parents[1]
ROOT = W.parents[2]
OBJ = EV / 'objects'
LOG = EV / 'logs'
assert not OBJ.exists(), 'Fresh independent object directory already exists'
OBJ.mkdir()
LOG.mkdir(exist_ok=True)
cfg = json.loads((W / 'environment.json').read_text())
freeze_path = W / 'SOURCE_FREEZE.json'
freeze = json.loads(freeze_path.read_text())
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def save(n, x): (EV / n).write_text(json.dumps(x, indent=2, ensure_ascii=False)+'\n')

sources = {Path(p).stem: (ROOT / p).resolve() for p in freeze['sources']}
assert len(sources) == freeze['source_count'] == 18
assert set(sources.values()) == {p.resolve() for p in W.glob('*.lean')}
for p, h in freeze['sources'].items(): assert sha(ROOT / p) == h, p

# The frozen files have single-line import headers. Only same-batch imports
# participate in the build ordering; all other module sources remain read-only.
imports = {m: re.findall(r'^import\s+(\S+)', p.read_text(), re.M)
           for m, p in sources.items()}
order, visiting, done = [], set(), set()
def visit(m):
    if m in done: return
    assert m not in visiting, ('cycle',m)
    visiting.add(m)
    for dep in imports[m]:
        if dep in sources: visit(dep)
    visiting.remove(m); done.add(m); order.append(m)
for m in sorted(sources): visit(m)

old_paths = [Path(p).resolve() for p in cfg['LEAN_PATH'].split(':')
             if Path(p).resolve() != (W / 'objects').resolve()]
assert all(not p.is_relative_to(W) for p in old_paths)
for base in old_paths:
    for m in sources:
        assert not (base / (m+'.olean')).exists(), ('forbidden fallback',base,m)
env = os.environ.copy()
env.pop('LEAN_SYSROOT', None); env.pop('LEAN_SRC_PATH', None)
env['LEAN_PATH'] = ':'.join([str(OBJ)] + [str(p) for p in old_paths])
save('environment.json', dict(tool=cfg['tool'],cwd=cfg['cwd'],LEAN_PATH=env['LEAN_PATH'],
    excluded_same_batch_normal_objects=str(W/'objects'),
    reused_old_search_prefixes=[str(p) for p in old_paths],
    source_search_paths=cfg['source_search_paths']))
save('build-order.json', order)

audit = ''.join('import '+m+'\n' for m in order)+'''
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := TARGETS
  liftIO do
    for m in env.header.moduleNames do
      IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
  for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if targets.contains m then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{ax.toList}"
'''.replace('TARGETS', '#['+', '.join('`'+m for m in order)+']')
audit_path = EV / 'AllDeclarations.lean'
audit_path.write_text(audit)
controls = [freeze_path, W/'environment.json', W/'compile.py', Path(__file__).resolve(),
            EV/'environment.json', EV/'build-order.json', audit_path]
tracked = list(sources.values()) + controls
def snapshot(): return {str(p):sha(p) for p in tracked}
before = snapshot()
save('hashes-before.json', before)
runs = []
def run(stage, cmd):
    start = time.monotonic()
    r = subprocess.run(cmd,cwd=cfg['cwd'],env=env,capture_output=True,text=True)
    log = r.stdout + r.stderr
    (LOG / (stage+'.log')).write_text(log)
    d = dict(stage=stage,command=cmd,exit_code=r.returncode,
             diagnostic_bytes=len(log.encode()),seconds=time.monotonic()-start,
             warning_count=log.count('warning:'))
    runs.append(d); save('runs.json',runs)
    print(stage,r.returncode,len(log.encode()),flush=True)
    return r.returncode, log

try:
    for m in order:
        code, log = run(m,[cfg['tool'],'-DmaxHeartbeats=4000000','--root='+str(W),
                          str(sources[m]),'-o',str(OBJ/(m+'.olean'))])
        assert code == 0 and log == '', (m,log)
    code, log = run('all-declarations',[cfg['tool'],'-DmaxHeartbeats=4000000',
                                      '--root='+str(EV),str(audit_path)])
    assert code == 0 and 'warning:' not in log, log
    loaded, decl = {}, []
    for line in log.splitlines():
        if line.startswith('LOAD\t'):
            _,mod,path = line.split('\t')
            loaded[mod] = dict(selected_path=path,real_path=str(Path(path).resolve()),
                               source_scope='fresh-batch' if mod in sources else 'reused-old-cache')
        if line.startswith('DECL\t'):
            _,mod,name,internal,private,axs = line.split('\t')
            axs = [a.strip() for a in axs.strip('[]').split(',') if a.strip()]
            decl.append(dict(module=mod,name=name,internal=internal=='true',
                             private=private=='true',axioms=axs))
    assert set(sources) <= loaded.keys()
    for m in sources:
        assert Path(loaded[m]['selected_path']) == OBJ/(m+'.olean'), (m,loaded[m])
        assert loaded[m]['real_path'] == str((OBJ/(m+'.olean')).resolve())
    assert all(d['module'] in sources for d in decl)
    assert all(any(d['module']==m for d in decl) for m in sources)
    allowed = {'propext','Classical.choice','Quot.sound'}
    assert all(set(d['axioms']) <= allowed for d in decl)
    public = [d for d in decl if not(d['internal'] or d['private'])]
    after = snapshot()
    save('hashes-after.json',after)
    save('actual-loader.json',loaded)
    save('compiled-declarations.json',decl)
    save('public-declarations.json',public)
    save('fresh-artifacts.json',{str(p):sha(p) for p in sorted(OBJ.iterdir()) if p.is_file()})
    ok = before == after
    result = dict(
        source_count=18,fresh_source_count=18,build_order=order,
        whole_source_zero_diagnostics=True,all_declaration_count=len(decl),
        public_count=len(public),
        module_counts={m:dict(all=sum(d['module']==m for d in decl),
            public=sum(d['module']==m for d in public)) for m in order},
        axioms=sorted({a for d in decl for a in d['axioms']}),
        actual_loaded_module_count=len(loaded),fresh_loaded_module_count=18,
        reused_old_loaded_module_count=len(loaded)-18,
        actual_loader_all_batch18_fresh=True,
        all_old_batch_target_object_fallbacks_excluded=True,
        frozen_sources_unchanged=ok,tracked_source_control_hash_count=len(before),
        runs=runs,toolchain=subprocess.check_output([cfg['tool'],'--version'],text=True).strip(),
        independent_empty_object_environment=True,
        independent_full_batch_mathematical_review=False,
        role='Mixed authorship: verifier authored four batch sources and mechanically rebuilt all eighteen in a new independent environment.',
        cache_scope='Native canonical/reference/package caches reused read-only, with actual loader provenance recorded. Old caches were not rebuilt and no 50k-artifact hash scan is claimed.',
        source_freeze_sha256=sha(freeze_path),
        recorded_utc=datetime.now(timezone.utc).isoformat(),**{'pass':ok})
    save('verification.json',result)
    print('FINAL',ok,'public',len(public),'all',len(decl),flush=True)
    if not ok: raise SystemExit(1)
except Exception:
    save('verification.json',dict(**{'pass':False},runs=runs,
        error=traceback.format_exc(),hashes_unchanged=before==snapshot(),
        recorded_utc=datetime.now(timezone.utc).isoformat()))
    raise
