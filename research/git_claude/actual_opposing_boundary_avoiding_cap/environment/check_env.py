"""Environment certification for CL-RESUME-OPPOSING-BOUNDARY-AVOIDING-CAP (diagnostic, no receipt).

Runs three closure dumps with plain `lean`, each under its own committed environment:
- mine: claude-q actual_original_opposing_boundary_curve (b8c1bd4b3), root opposingBoundaryCurveTarget_holds;
- c4:   agent/codex-4 actual_fixed_curve_cap_avoidance (d89e095ff), root fixedCurveCapAvoidanceTarget_holds;
- final: THIS scope's environment, root opposingBoundaryAvoidingCapTarget_holds.
Each dump lists every constant in the transitive closure with its module, Expr.hash of type and value.
Then it checks:
 (1) every final-closure constant present in a side closure has the SAME type/value hash as in EVERY side containing it;
 (2) every other final-closure constant is owned, or comes from a module that is in a side env's import closure
     and resolves there to a byte-identical olean;
 (3) the modules whose loaded olean differs (sha256) from a side env containing them are listed;
 (4) the relocated constants (side module != final module) are listed, and the c4 NativeInteriorCharts constants are
     compared as full printed expressions against CapPairingCompletionCharts, modulo the hygienic module prefix.
"""
import json, os, subprocess, sys, hashlib, time, collections
S = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
G = os.path.dirname(S)
D = os.path.join(S, 'build/diagnostics')
c4json = subprocess.run(['git', '-C', S, 'show', 'agent/codex-4:research/git_codex/actual_fixed_curve_cap_avoidance/environment/environment.json'],
                        capture_output=True, text=True, check=True).stdout
envs = {'mine': json.load(open(os.path.join(G, 'actual_original_opposing_boundary_curve/environment/environment.json'))),
        'c4': json.loads(c4json),
        'final': json.load(open(os.path.join(S, 'environment/environment.json')))}
runs = [('mine', 'SideMine.lean'), ('c4', 'SideC4.lean'), ('final', 'Final.lean'), ('c4', 'FullC4.lean'), ('final', 'ModsCombined.lean')]
def run(k, f):
    e = dict(os.environ); e['LEAN_PATH'] = envs[k]['LEAN_PATH']
    t = time.time(); p = subprocess.run([envs[k]['lean'], os.path.join(D, f)], env=e, capture_output=True, text=True, timeout=900)
    print(f'RUN {k} {f} exit {p.returncode} {time.time()-t:.1f}s {p.stdout.strip()[-200:]} {p.stderr.strip()[-300:]}')
    if p.returncode: sys.exit(1)
for k, f in runs: run(k, f)
def load(p):
    d = {}
    for l in open(p):
        n, m, t, v = l.rstrip('\n').split('\t'); d[n] = (m, t, v)
    return d
side = {'mine': load('/tmp/aobc_side_mine.tsv'), 'c4': load('/tmp/aobc_side_c4.tsv')}
fin = load('/tmp/aobc_final.tsv')
mods = {'mine': set(open('/tmp/aobc_mods_side_mine.txt').read().split()), 'c4': set(open('/tmp/aobc_mods_side_c4.txt').read().split()),
        'final': open('/tmp/aobc_mods_final.txt').read().split()}
def resolve(path, m):
    parts = m.split('.')
    for p in path:
        if os.path.isdir(os.path.join(p, parts[0])) or os.path.exists(os.path.join(p, parts[0]) + '.olean'):
            return os.path.join(p, *parts) + '.olean'
P = {k: v['LEAN_PATH'].split(':') for k, v in envs.items()}
H = {}
def h(f):
    if f not in H: H[f] = hashlib.sha256(open(os.path.realpath(f), 'rb').read()).hexdigest()
    return H[f]
differ = collections.defaultdict(list); same = collections.defaultdict(set)
for m in mods['final']:
    fx = resolve(P['final'], m)
    for k in ('mine', 'c4'):
        if m in mods[k]:
            (same[k].add(m) if h(fx) == h(resolve(P[k], m)) else differ[k].append(m))
owned = {'BoundaryAvoidCapTarget', 'BoundaryAvoidCap'}
bad = []; nside = 0; relocated = collections.Counter(); extra = collections.Counter()
for n, (m, t, v) in fin.items():
    ins = [k for k in side if n in side[k]]
    if ins:
        nside += 1
        for k in ins:
            if side[k][n][1:] != (t, v): bad.append((n, k))
            if side[k][n][0] != m: relocated[(k, side[k][n][0], m)] += 1
    elif m in owned: extra['owned'] += 1
    elif any(m in same[k] for k in side): extra['byte-identical module'] += 1
    else: bad.append((n, 'unverified'))
def rows(p): return {l.split('\t')[0]: l for l in open(p).read().split('\n') if l}
norm = lambda s: s.replace('_@.CapPairingCompletionCharts.', '_@.MOD.').replace('_@.NativeInteriorCharts.', '_@.MOD.')
a, b = rows('/tmp/aobc_full_c4.txt'), rows('/tmp/aobc_full_combined.txt')
full_eq = sum(1 for n in a if n in b and norm(a[n]) == norm(b[n]))
print(f'FINAL closure {len(fin)}; in a side closure {nside}; extra {dict(extra)}; MISMATCH/UNVERIFIED {len(bad)} {bad[:10]}')
print(f'SIDE closures mine {len(side["mine"])} c4 {len(side["c4"])}')
for k in ('mine', 'c4'): print(f'MODULES byte-different vs {k}: {sorted(differ[k])}; byte-identical {len(same[k])}')
print(f'MODULES final {len(mods["final"])}; mine-closure modules not loaded: {len(mods["mine"] - set(mods["final"]))}; c4: {len(mods["c4"] - set(mods["final"]))}')
print(f'RELOCATED {dict(relocated)}')
print(f'FULL-EXPR c4 NativeInteriorCharts vs CapPairingCompletionCharts (modulo hygiene prefix): {full_eq}/{len(a)} equal; same names {set(a) == set(b)}')
print('RESULT', 'PASS' if not bad else 'FAIL')
