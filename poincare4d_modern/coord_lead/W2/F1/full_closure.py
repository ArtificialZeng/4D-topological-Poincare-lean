#!/usr/bin/env python3
"""Full import closure (outside Mathlib) for both Layer A root modules.

Flat-namespace research modules are resolved in the priority order of the
environment.json LEAN_PATH that was used to compile UniverseActualPunctureSmoothing.
"""
import json, os, re, hashlib

STABLE = "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435"
FORMAL = os.path.join(STABLE, "formal")
DG = os.path.join(STABLE, "differential-geometry")

env = json.load(open("/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/universe_actual_puncture_smoothing/environment.json"))
lp = env['LEAN_PATH'].split(':')

def flat_src_dirs():
    out = []
    for p in lp:
        p = p.rstrip('/')
        if p.endswith('/objects'):
            out.append(p[:-len('/objects')])
        elif p.endswith('/build'):
            out.append(p[:-len('/build')])
    return out

FLAT_DIRS = flat_src_dirs()

IMPORT_RE = re.compile(r'^\s*import\s+([A-Za-z0-9_\.]+)')

def resolve_module(mod):
    parts = mod.split('.')
    if parts[0] == 'Mathlib':
        return None
    if parts[0] == 'Poincare4D':
        p = os.path.join(FORMAL, 'Poincare4D', *parts[1:]) + '.lean'
        return p if os.path.exists(p) else None
    if parts[0] == 'PoincareLib':
        p = os.path.join(FORMAL, 'PoincareLib', *parts[1:]) + '.lean'
        return p if os.path.exists(p) else None
    if parts[0] == 'DifferentialGeometry':
        p = os.path.join(DG, 'DifferentialGeometry', *parts[1:]) + '.lean'
        return p if os.path.exists(p) else None
    if parts[0] == 'third_party':
        p = os.path.join(FORMAL, 'third_party', *parts[1:]) + '.lean'
        return p if os.path.exists(p) else None
    # flat research module: look in FLAT_DIRS priority order
    for d in FLAT_DIRS:
        p = os.path.join(d, mod + '.lean')
        if os.path.exists(p):
            return p
    return None

def parse_imports(path):
    out = []
    with open(path, 'r', encoding='utf-8') as f:
        for line in f:
            m = IMPORT_RE.match(line)
            if m:
                out.append(m.group(1))
    return out

def compute_closure(roots):
    closure = {}
    unresolved = set()
    seen = set()
    stack = list(roots)
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        seen.add(mod)
        src = resolve_module(mod)
        if src is None:
            unresolved.add(mod)
            continue
        closure[mod] = src
        for imp in parse_imports(src):
            if imp not in seen:
                stack.append(imp)
    return closure, unresolved

if __name__ == '__main__':
    roots = ['UniverseActualPunctureSmoothing', 'Poincare4D.Freedman.Proper.ActualBareProductConsumer']
    closure, unresolved = compute_closure(roots)
    print(f"CLOSURE_MODULES={len(closure)}")
    total = 0
    for mod in sorted(closure):
        src = closure[mod]
        n = sum(1 for _ in open(src, encoding='utf-8'))
        total += n
    print(f"CLOSURE_TOTAL_LINES={total}")
    from collections import Counter
    c = Counter(m.split('.')[0] for m in closure)
    for k, v in sorted(c.items()):
        print(f"  {k}: {v}")
    # write full list to file
    with open('coord_lead/W2/F1/closure.tsv', 'w') as f:
        for mod in sorted(closure):
            src = closure[mod]
            n = sum(1 for _ in open(src, encoding='utf-8'))
            h = hashlib.sha256(open(src, 'rb').read()).hexdigest()
            f.write(f"{mod}\t{src}\t{h}\t{n}\n")
    print("wrote coord_lead/W2/F1/closure.tsv")
