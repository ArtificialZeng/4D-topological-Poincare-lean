#!/usr/bin/env python3
"""Compute the full import closure (outside Mathlib) of the two Layer A root modules."""
import os, re, sys, hashlib

# Search roots for source files, in priority order.
STABLE = "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435"
FORMAL = os.path.join(STABLE, "formal")
DG = os.path.join(STABLE, "differential-geometry")

# Roots for the research flat-namespace modules (UniverseActualPunctureSmoothing branch).
RESEARCH_ROOTS = [
    "/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex",
    "/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek",
    "/Users/zeng/Lean4D-worktrees/integration/coord/dispatch",
    "/Users/zeng/Lean4D-worktrees/codex/research/git_codex",
]

IMPORT_RE = re.compile(r'^\s*import\s+([A-Za-z0-9_\.]+)')

# Module name -> file path resolvers.
def resolve_module(mod):
    """Return source file path for a module name, or None if Mathlib/unresolved."""
    parts = mod.split('.')
    # Mathlib and other deps we do NOT vendor.
    if parts[0] == 'Mathlib':
        return None
    if parts[0] in ('Poincare4D',):
        p = os.path.join(FORMAL, 'Poincare4D', *parts[1:]) + '.lean'
        return p if os.path.exists(p) else None
    if parts[0] in ('PoincareLib',):
        p = os.path.join(FORMAL, 'PoincareLib', *parts[1:]) + '.lean'
        return p if os.path.exists(p) else None
    if parts[0] in ('DifferentialGeometry',):
        p = os.path.join(DG, 'DifferentialGeometry', *parts[1:]) + '.lean'
        return p if os.path.exists(p) else None
    if parts[0] == 'third_party':
        p = os.path.join(FORMAL, 'third_party', *parts[1:]) + '.lean'
        return p if os.path.exists(p) else None
    # Flat-namespace research module.
    for root in RESEARCH_ROOTS:
        p = os.path.join(root, mod + '.lean')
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
    closure = {}          # module -> resolved source path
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
    roots = [
        'UniverseActualPunctureSmoothing',
        'Poincare4D.Freedman.Proper.ActualBareProductConsumer',
    ]
    closure, unresolved = compute_closure(roots)
    print(f"=== CLOSURE: {len(closure)} modules ===")
    total_lines = 0
    for mod in sorted(closure):
        src = closure[mod]
        with open(src, 'r', encoding='utf-8') as f:
            nlines = sum(1 for _ in f)
        total_lines += nlines
        h = hashlib.sha256(open(src,'rb').read()).hexdigest()
        print(f"{mod}\t{src}\t{hashlib.sha256(open(src,'rb').read()).hexdigest()[:16]}\t{nlines}")
    print(f"\n=== TOTAL LINES: {total_lines} ===")
    print(f"\n=== UNRESOLVED (excluded, should be Mathlib/deps): {len(unresolved)} ===")
    for u in sorted(unresolved):
        print(u)
