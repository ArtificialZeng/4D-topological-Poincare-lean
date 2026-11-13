# LEAD-CX-SMOOTH-LEAVES (lead: Claude, 2026-11-13): SmoothStage leaves S1, S2, A0, then S6 (each S–M)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state, no installs, no toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official, receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe; iterate there first). Environment prepared and tested by the lead:
  `dev/probe/Imp.lean` imports `SmoothStageTargets`, `SmoothStageReduction`, `StageInterior`, `ChartFamily`, `CanonCharts`, `SeamTarget`
  (run 001 exit 0). Do not edit `environment/`. Caps 240 s / 8 GiB per module. Prefix every module name with `SSLeaf`.
- HARD OUTPUT CAP: no tool output above 8 KB. Never `cat` a whole Lean or Mathlib file; `grep -n` and `sed -n 'a,bp'` with at most 60
  lines; logs through `tail -20`. (Sessions died today with "Bad Request" after 100–140 KB outputs.)
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes PER LEAF: three failed OFFICIAL builds or fifteen failed probes; then stop that leaf, record the last error and your
  diagnosis in `HANDOFF.md`, and go on with the next leaf.
- The original theorem `poincare_4d_topological` is INCOMPLETE. These are lemmas; do NOT claim or attempt `singleSeamRoundingTarget` or
  `stageBaseTarget` themselves (their frozen statements are under independent review right now).
- Keep `HANDOFF.md` current after every leaf.

Scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_smooth_stage_leaves`.

## Inputs
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_smooth_stage` (author Fable 5.2): `PROOF_DAG.md` rows S1, S2, S6, A0
(statements, sizes, suppliers), `PLAN.md` §4 (formulas of the model `seamModel`, `phaseWindow`, crossing and rim charts), frozen
`source/SmoothStageTargets.lean` (`StageBase`, `SeamCollar`, `RoundedSeam`, `Compat`, `AmbientPatch`), `source/ChartFamily.lean`
(`AmbientPatch.half_compat`, `compat_of_local`), `source/StageInterior.lean` (the method A0 reuses).

## Leaves (in this order; one module each, officially compiled)
1. S1 `SSLeafPow.lean` (Mathlib level): `u ↦ u^(2/3)` is a homeomorphism from `{u : ℂ | u = 0 ∨ |arg u| ≤ 3π/4}` onto
   `{w : ℂ | 0 ≤ w.re}` with inverse `w ↦ w^(3/2)`; both maps are `ContDiffOn ℝ ∞` on the complement of `0` inside `slitPlane`.
   Write the exact statements in `PLAN.md` first (choose the branch via `Complex.cpow` with the principal `arg`; check the endpoint
   `|arg u| = 3π/4 ↦ |arg w| = π/2` by a probe before anything else). Suppliers: `Complex.cpow_def_of_ne_zero`, `Complex.contDiffAt_log`,
   `Complex.continuousAt_cpow_const`, `Complex.arg` lemmas.
2. S2 `SSLeafCrossing.lean`: the crossing charts of PROOF_DAG S2 as `AmbientPatch` of `Γ` on `{‖ζ‖ < δ} ∩ phaseWindow τ₀`, pairwise
   `Compat` by integer translation, stated for an arbitrary `C : SeamCollar B s` (hypotheses: exactly the fields used).
3. A0 `SSLeafCarrier.lean`: distinct closed seams are disjoint; a block minus its closed seams is open in the Stage and embeds openly;
   `seamLocus` is closed (method of `StageInterior`; suppliers `disjoint_explicitAttachMaps`,
   `ExplicitFiniteTubeProtection.disjoint_tube_outerCollar`, `adjacent_block_equal_iff`).
4. S6 `SSLeafFields.lean` (only after 1–3): the `RoundedSeam` fields `cover`, `off_others`, `reads`, `base` from the charts of S2 and
   S3/S4 GIVEN as hypotheses (S3–S5 are not yours); i.e. a lemma `roundedSeam_of_charts` whose hypotheses are exactly the chart
   families and their `Compat` facts.
5. Throwing audit `SSLeafAudit` (exact statements; owned constants safe and std3; explicit constant-closure walk throwing on unknown
   constants), `REPORT.md`, `HANDOFF.md`.
Final message: status per leaf, official exit codes, `HANDOFF.md` path.
