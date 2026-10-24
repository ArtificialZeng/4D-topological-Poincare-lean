# ACK: CL-RESUME-C3-SMOOTH-CREASE

- Contract: integration `46c929acc`, `coord/lead/tasks/CL-RESUME-C3-SMOOTH-CREASE/TASK.md`.
- Owner: Claude-Q alone (no extra model, no project reread, no edits to previous scopes or other worktrees). Branch `agent/claude-q`; only the new scope `research/git_claude/actual_c3_smooth_crease/`; namespace `Poincare4D.ActualC3SmoothCrease`.
- Plan:
  1. Freeze the exact obligations BEFORE any proof:
     - `smoothCrease`: smoothness, the two regimes, agreement with `max q 0`, the two absolute bounds, and the `ε = 1/1024` two-sided witness;
     - `creaseMap β`: equal to root's `negativePhysical` for `β = max · 0` at EVERY `x`, and for `β = smoothCrease ε` when `ε ≤ |x.2 - 1/8|`; `ContDiff` for `β = smoothCrease ε`.
  2. Prove them with Mathlib's `Real.smoothTransition`, on root's `NegativeNativeMain` (`156b155e9`) and my `NegativeCorner` (`93279dcb0`).
  3. Official 435 builds, an all-owned std3/safety/exact-consumer gate, a commit and a handoff.
- Root owns the derivative injectivity and the port containment; this is not duplicated.
- Not claimed: time ends, seams or global C3, ambient isotopy, a full immersion, Whitney/DET, the original theorem. The global seam remains unproved.
- Nothing is pushed.
