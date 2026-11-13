# LEAD-CX-STAGE-BASE-A5, continuation 8 (lead: Claude, 2026-11-14): A1-shape identification, then the three coordinate records

Accepted by the lead's gate `AcceptStageBaseA5R4c` (commit `d174c81bf3`): the localisation iffs, the indexed-atlas common-chart constructors
`common_from_outside_coordinates`, `common_from_port_coordinates`, phase-chart compatibility, the outside endpoint reduction, and
`smoothStage_of_A2certified_of_common_cases`. Same scope, boundaries, prefix `SBA5`, output cap 8 KB, probe first, strikes = official builds.

## Step 1 (it unblocks all three cases): `SBA5R4ShapeIndex`
Your HANDOFF (l. 3): the case input `e` carries `A1Shape sign e` (literal formula + GoodChart data) but no selected index of
`CertifiedRawAtlas.raw`, so `raw.compat` cannot be applied. Prove an identification lemma from the construction of the certified atlas
(`baseOfA1Certified`, `SBase.A1`, the five A1 shapes): for every `e` with `A1Shape sign e` and every point `x ∈ e.source`, there is a selected index
`i` with `x ∈ (raw.chart i).source` and `Compat e (raw.chart i)` (best: `raw.chart i = e` when the atlas literally consists of the A1 shapes;
otherwise compatibility from the shape's literal formula and the selected chart's formula, which are the same affine/plumbing models). Read how
the raw atlas indexes its charts first and record in `PLAN.md` which form holds. If neither holds, state precisely why: that would mean the frozen
case Props quantify over charts outside the atlas, and the lead must restate them.
## Step 2: the three coordinate records (one module each, ≤ 300 lines)
- `SBA5R4OutsideRecord`: the restricted parent `OutsideCoordinates` at a depth-0 outside point, from `P.outside_formula` and
  `pcollA3OutsideTarget_holds` (forward/inverse identities, smoothness); then `boundaryOutsideCaseTargetR4_holds` by
  `common_from_outside_coordinates` + step 1.
- `SBA5R4PortRecord`: the `FullPortCoordinates` on a restricted parent source at a depth-0 cone point, from the certificate (`ContDiffOn` on the open
  box, invertible derivative, `SBA5R4JunctionInverse`); then `boundaryConeCaseTargetR4_holds`.
- `SBA5R4LocalRecord`: identify the pinned plumbing model and its inverse with the block boundary chart coordinates (the local formula is stated
  in plumbing coordinates: find the block chart whose formula is that model); then `boundaryLocalCaseTargetR4_holds`.
## Step 3
`SBA5R4Close`: `smoothStage_of_A2certified : pcollA2CertifiedTargetR2 → smoothStageTarget`. Audit `SBA5AuditR4d`, `REPORT.md`, `HANDOFF.md`.
Final message (≤ 20 lines): status per step, official exit codes, exact hypothesis list of the final theorem, `HANDOFF.md` path.
