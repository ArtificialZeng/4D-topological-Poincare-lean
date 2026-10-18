from pathlib import Path
import hashlib, json, os, re, subprocess, time
from datetime import datetime, timezone

W = Path(__file__).resolve().parents[1]
D = W / 'development'
M = 'IntervalRaiseLift'
C = json.loads((W / 'environment.json').read_text())
OUT = D / 'interval-raise-author-objects'
PRE = D / 'interval-raise-prerequisite-objects'
assert not OUT.exists() and not PRE.exists(), 'Fresh prefixes must not already exist'
OUT.mkdir(); PRE.mkdir()
seen = set()
def visit(m):
    if m in seen: return
    seen.add(m)
    for dep in re.findall(r'^import\s+(\S+)', (W / (m + '.lean')).read_text(), re.M):
        if (W / (dep + '.lean')).is_file(): visit(dep)
visit(M)
deps = sorted(seen - {M})
scope = [W / (m + '.lean') for m in sorted(seen)]
scope += [W / 'environment.json', W / 'compile.py', Path(__file__).resolve()]
for m in deps:
    fs = sorted((W / 'objects').glob(m + '.olean*'))
    assert any(p.name == m + '.olean' for p in fs), m
    for p in fs:
        (PRE / p.name).symlink_to(p.resolve())
        scope.append(p)
def snapshot():
    return {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in scope}
before = snapshot()
env = os.environ.copy()
env.pop('LEAN_SYSROOT', None); env.pop('LEAN_SRC_PATH', None)
old = C['LEAN_PATH'].split(':')
env['LEAN_PATH'] = ':'.join([str(OUT), str(PRE)] +
    [p for p in old if Path(p).resolve() != (W / 'objects').resolve()])
runs = []
def run(args, log, inp=None):
    t = time.monotonic()
    r = subprocess.run(args, input=inp, cwd=C['cwd'], env=env,
                       text=True, capture_output=True)
    txt = r.stdout + r.stderr
    (D / log).write_text(txt)
    runs.append(dict(command=args, exit_code=r.returncode,
        seconds=time.monotonic()-t, diagnostic_bytes=len(txt.encode())))
    return r.returncode, txt
code, log = run([C['tool'], '-DmaxHeartbeats=4000000', '--root='+str(W),
    str(W / (M+'.lean')), '-o', str(OUT / (M+'.olean'))], M+'.fresh.log')
assert code == 0 and log == '', log
pubs = ['intervalRaise', 'exists_intervalRaise_lift']
audit = 'import '+M+'\n' + ''.join(
    '#print axioms PunctureSmoothing.Microbundle.'+p+'\n' for p in pubs) + '''
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx.toNat]! == `IntervalRaiseLift then
        let ax ← collectAxioms n
        unless ax.all (allowed.contains ·) do throwError "Unexpected axioms {n}: {ax}"
        liftIO <| IO.println s!"DECL\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{ax.toList}"
'''
(D / (M+'.AxiomAudit.lean')).write_text(audit)
code, log = run([C['tool'], '--stdin'], M+'.axioms.log', audit)
decls = [l.split('\t') for l in log.splitlines() if l.startswith('DECL\t')]
public = [x[1] for x in decls if x[2:4] == ['false', 'false']]
after = snapshot()
ok = (code == 0 and len(public) == 2 and before == after and len(decls) >= 2)
result = dict(source=str(W/(M+'.lean')), sha256=before[str(W/(M+'.lean'))],
    new_source_count=1, public_count=len(public), public_inventory=public,
    all_compiled_count=len(decls), fresh_source_zero_diagnostics=True,
    all_compiled_axioms_only_std3=code == 0,
    hashes_before=before, hashes_after=after, source_controls_and_reused_objects_unchanged=before == after,
    reused_same_batch_modules=deps, target_normal_object_excluded_from_search_path=True,
    cache_scope='Fresh own source only; exact same-batch prerequisite source and object hashes recorded. Old canonical/reference/package caches reused. This is not a whole-closure rebuild.',
    runs=runs, recorded_utc=datetime.now(timezone.utc).isoformat(),
    **{'pass':ok})
(D / (M+'.author-verification.json')).write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['pass','sha256','public_count','all_compiled_count']},indent=2),flush=True)
if not ok: print(log); raise SystemExit(1)
