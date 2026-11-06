#!/usr/bin/env python3
"""Rebuild the scope-local Mathlib union overlay (symlink tree) and print its certificate.

Lean resolves the `Mathlib` prefix to the FIRST LEAN_PATH entry containing `Mathlib/`. The genuine
`WhiteheadPlacedFlat` import closure needs a few Mathlib modules (e.g. `Mathlib.Topology.Instances.CantorSet`) that
exist only in the cantor-gap packet tree. The overlay is the union of the two read-only trees below, with zero byte
conflicts. The certificate is the sha256 of the sorted list of (relative path, sha256 of target bytes)."""
import hashlib, os, sys
A = '/Users/zeng/Lean4D-worktrees/claude/research/git_claude/multichild_framed/mathlib-objects'
B = '/Users/zeng/Lean4D-worktrees/integration/coord/dispatch/deepseek-cantor-gap-intervals/mathlib-objects'
OV = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'mathlib-overlay')
entries = {}
conflicts = 0
for root in (A, B):
    for dp, dn, fn in os.walk(root, followlinks=True):
        for f in fn:
            src = os.path.join(dp, f); rel = os.path.relpath(src, root)
            h = hashlib.sha256(open(src, 'rb').read()).hexdigest()
            if rel in entries:
                if entries[rel][1] != h: conflicts += 1
                continue
            entries[rel] = (src, h)
if conflicts: sys.exit('byte conflicts: %d' % conflicts)
if '--check' not in sys.argv:
    for rel, (src, _) in entries.items():
        dst = os.path.join(OV, rel)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        if not os.path.lexists(dst): os.symlink(src, dst)
cert = hashlib.sha256(''.join('%s %s\n' % (r, entries[r][1]) for r in sorted(entries)).encode()).hexdigest()
print('files', len(entries), 'conflicts', conflicts, 'certificate', cert)
