#!/bin/bash
# Union Mathlib object overlay for compile-mc.sh (read-only sources; symlinks only).
# Lean resolves every Mathlib module to the FIRST LEAN_PATH entry that has a Mathlib/ directory. In the shared
# runtime that entry is the peer-review symlink bank PRV below, which lacks Mathlib/Data/Setoid/Basic, needed by the
# library ActualTreeRegions. This overlay links every PRV file, plus each file of the official Mathlib build that PRV
# lacks. All 3983 shared oleans are byte-identical (checked 2026-10-21), so the earlier modules are unchanged.
set -e
M=/Users/zeng/Lean4D-worktrees/claude/research/git_claude/multichild_framed
P=/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182
PRV=$P/research/parallel_codex/proper_morse_handle_charts_peer_review/evidence/objects
REAL=$P/stable435/formal/.lake/packages/mathlib/.lake/build/lib/lean
OUT=$M/mathlib-objects
python3 - "$PRV" "$REAL" "$OUT" <<'PY'
import os, sys
prv, real, out = sys.argv[1:]
n = 0
for base in (prv, real):
    root = os.path.join(base, 'Mathlib')
    for d, _, files in os.walk(root, followlinks=False):
        rel = os.path.relpath(d, base)
        os.makedirs(os.path.join(out, rel), exist_ok=True)
        for f in files:
            dst = os.path.join(out, rel, f)
            if not os.path.lexists(dst):
                os.symlink(os.path.join(d, f), dst)
                n += 1
print("overlay links created:", n)
PY
