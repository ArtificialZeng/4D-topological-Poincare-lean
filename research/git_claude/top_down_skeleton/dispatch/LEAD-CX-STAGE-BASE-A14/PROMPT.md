# LEAD-CX-STAGE-BASE-A14 (lead: Claude, 2026-11-13): `stageBaseTarget` leaves A4 (child collar) then A1 (one-block boundary charts) (M–L)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state, no installs, no toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official, receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe; iterate there first). Environment prepared and tested by the lead:
  `dev/probe/Imp.lean` imports `SmoothStageTargets`, `StageInterior`, `ChartFamily`, `CanonCharts`, `HalfCollarTarget`, `JunctionTarget`,
  `SeamTarget`, `RevCollarOutside` (run 001 exit 0). Do not edit `environment/`. Caps 240 s / 8 GiB per module. Prefix modules `SBase`.
  Put ONLY official receipts into `build/` (other JSON goes to `dev/`).
- HARD OUTPUT CAP: no tool output above 8 KB. Never `cat` a whole Lean or Mathlib file; `grep -n` and `sed -n 'a,bp'` with at most 60
  lines; logs through `tail -20`.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes per module: three failed OFFICIAL builds or fifteen failed probes; then stop that module, record the last error and
  your diagnosis, and go on with what does not depend on it.
- The original theorem `poincare_4d_topological` is INCOMPLETE. These are LEMMAS for `stageBaseTarget`; do not claim the target.

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_stage_base_blocks`.

## Inputs (read with the output cap)
- Design: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_smooth_stage` (`PLAN.md`, `PROOF_DAG.md` rows A1 and A4, frozen
  `source/SmoothStageTargets.lean`: `StageBase`, `SeamCollar` fields `childChart`, `childChart_apply`, `childChart_base`,
  `child_interior`, `emb`, `seam`, `parent`; `source/ChartFamily.lean`, `CanonCharts.lean`).
- Review: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_smooth_stage/REVIEW.md` (§1 and §5; frozen targets
  PASS_WITH_SCOPE; leaves need exact statements first) and its compiled `source/RevCollarOutside.lean` (an actual Stage-valued outside-arc
  open embedding at the unary seam 1 → 2, literal `parentCoord`/`childCoord`, with `outside_arc_domain_nonempty`): reuse its method.
- Suppliers named in PROOF_DAG: `FiniteChildOuterCollar.collar`, the child half of `outsideArcSeamChart_holds`, the `correctedMark`
  formula (A4); `collarRadialInv`, `FiniteOrientationTransitions.chartMap_overlap_transition`,
  `FiniteBoundaryRegularCover.every_original_boundary_point` (A1).

## Items (statements FIRST, then proofs)
1. `PLAN.md` + `SBaseStatements.lean` (official compile, sha256 in `STATEMENT_FREEZE.sha256`): the exact Lean statements, as named
   `Prop` definitions, of A4 (child collar `Γ⁺ = childCoord`: open embedding near the outer face, normal sheet included, `childChart`
   compatible with the A1 sheet chart of the child) and of A1 (one block, boundary charts off the tubes: outside normal sheet; plumbing
   sheets and the concave corner torus in the coordinates `(D, σ, α₁, α₂)` of `collarRadius1/2`; root outer face and convex rim; all
   compatible with `blockFamily`). Domains explicit, as the review demands (no "near"). Each statement must be phrased so that it plugs
   into the frozen `StageBase`/`SeamCollar` fields; say which field in a comment.
2. `SBaseChild.lean`: prove A4.
3. `SBaseBlockCharts*.lean`: prove A1 (split by boundary stratum; one module per stratum).
4. Throwing audit `SBaseAudit` (exact statements; owned constants safe and std3; explicit constant-closure walk throwing on unknown
   constants), `REPORT.md`, `HANDOFF.md` after every module.
Final message: status per item, official exit codes, `HANDOFF.md` path.
