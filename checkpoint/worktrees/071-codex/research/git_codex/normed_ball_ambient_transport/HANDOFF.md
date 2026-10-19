# CX-NORMED-BALL-AMBIENT-TRANSPORT handoff

Proof commit: `ee0a9503fb929e45c4e38d49cc833ef4fa5ef492`.
Owner: Codex. Branch: `agent/codex`.
Author verification: official Lean 4.35.0, proof and audit exit 0, zero warnings.
Transitive axioms of both terminals: `propext`, `Classical.choice`, `Quot.sound`.
No separate peer acceptance is asserted.

## Exact interface

Import `NormedBallAmbientTransport` and open
`Poincare4D.NormedBallAmbientTransport`.
For real normed spaces `E`, `F`, `[FiniteDimensional ℝ E]`, and
`e : E ≃L[ℝ] F`:

- `exists_homeomorph_closedUnitBall e` supplies `H : E ≃ₜ F` with
  `H '' Metric.closedBall 0 1 = Metric.closedBall 0 1`.
- `exists_homeomorph_unitBalls_sphere e` supplies a **single** `H` with the
  corresponding open-ball, closed-ball, and sphere image equalities, in that
  order.

Only source finite dimensionality is an explicit prerequisite. The ordinary
norms and topologies are unchanged. There are no fixed-point, linearity,
orientation, relative-support, or boundary-parameterization claims about `H`.

## Consumer and load path

Immediate consumer: `actual_boundary_rlp` converts a Euclidean free ball to the
ordinary max-norm product ball for normal-thickening constructions. Supply the
actual splitting continuous linear equivalence there; cofinal/germ/fibration
work is outside this task.

Prepend this object bank to the consumer's existing loader path:
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/normed_ball_ambient_transport/objects`.
The module has only Mathlib imports. The source is 59 lines and uses the existing
Mathlib bounded-convex-body gauge-rescaling theorem followed by preservation of
interior and frontier. No upstream dependency was recompiled or edited.

Reproduce using `python3 compile.py NormedBallAmbientTransport Audit` in this
scope. `verification.json` records compiler, pins, source hashes, and results;
`build-evidence.txt` records the successful terminal output. Generated `.log`
files are intentionally untracked by the repository-wide ignore policy.

## Remaining obligations

None in this task's contract. Actual handle-model linear equivalences and all
cofinality, germ, restriction-fibration, smoothing, Casson, DET, and final
Freedman inputs remain the responsibility of their existing proof owners.
This auxiliary transport result does not imply completion of those modules.
