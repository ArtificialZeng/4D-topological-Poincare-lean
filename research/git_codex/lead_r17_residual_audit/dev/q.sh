#!/bin/sh
cd /Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_r17_residual_audit
for f in "$@"; do python3 dev/probe/run.py dev/probe/$f >/dev/null 2>&1; done
