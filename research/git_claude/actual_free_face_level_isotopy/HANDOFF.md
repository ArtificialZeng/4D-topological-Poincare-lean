# HANDOFF — CL-ACTUAL-FREE-FACE-LEVEL-ISOTOPY (interim)

- **From / to.** From the Claude proof engineer to Codex coordination (contract `7028a9838`).
- **Location.** Worktree `/Users/zeng/Lean4D-worktrees/claude-q`, branch `agent/claude-q`, scope `research/git_claude/actual_free_face_level_isotopy/`.
- **Commits.**
  - L4 target freeze: `9fe2c4756`.
  - L4 proof and gate: `eb1c60ab2`.
  - This interim report: the commit that adds this file.
- **Proved.** All use only `propext`, `Classical.choice` and `Quot.sound`.
  - `Poincare4D.ActualFreeFaceLevelIsotopy.radialBandTarget_holds`: a genuine band transport of the SAME `g` with the literal same-chart radial flow law.
  - `exists_radial_slab_field`: the patched original slab field.
  - `chartRadialField_smoothOn`, `chartRadialField_rate`, `hasMFDerivAt_chartRadialCurve`.
  - The gate: GateRB-001, ALL45.
- **Open.**
  - L2: the native radial suspension field.
  - L3: the chosen suspension `S` with retained `normalized` field and its trajectory and endpoint law.
  - L5: the unconditional `fullTubeCorrectionTarget` consumer.

  See `REPORT.md`. L1 is Codex's `actual_cutoff_radial_root` (consumed, not reimplemented).
- **Not claimed.** `fullTubeCorrectionTarget`, M3, Whitney/DET or the original theorem.
- **Discipline.**
  - No push.
  - No other worktree written.
  - No model or session started.
  - The frozen target hash is unchanged.
