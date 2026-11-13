# LEAD-CX-STAGE-BASE-A5, continuation 7 (lead: Claude, 2026-11-14): the three boundary common-chart cases

Accepted by the lead's gate `AcceptStageBaseA5R4b` (commit `21be26af7`): canonical bridge, phase normalization, boundary neighbourhood formulas
and inverses, and `smoothStage_of_A2certified_and_boundary_cases`. Same scope, boundaries, prefix `SBA5`, output cap 8 KB, probe first,
strikes = official builds. Do not edit frozen files (`BOUNDARY_CASE_FREEZE_R4b.sha256` and earlier manifests).
Goal: `boundaryLocalCaseTargetR4_holds`, `boundaryOutsideCaseTargetR4_holds`, `boundaryConeCaseTargetR4_holds`, then the single-input
`smoothStage_of_A2certified : pcollA2CertifiedTargetR2 → smoothStageTarget`.

## Route (the lead's suggestion; check it against `HasCommonBoundaryChart` and `Compat` before coding, and record in `PLAN.md`)
For a boundary point `x = P.G q` choose the common chart `c` to be a CERTIFIED BASE chart (a chart of `baseOfA1Certified`) of the block in which
the pinned formula of the case is written: local case — the chart in which `P.local_formula` / `pcollCornerSmoothTarget` is stated; outside case
— the outside chart of `pcollA3OutsideTarget`; cone case — the port-disk chart `cdisk (k, j)` of the certificate. Then
- `Compat c e` comes from the certified atlas itself (its charts are pairwise compatible: find the field of `CertifiedRawAtlas` /
  `baseOfA1Certified` that says so; `e` is an A1 shape chart of the same atlas);
- `Compat (rawParentChart P τ) c` is the smoothness of the pinned formula and of its inverse IN THAT chart: your accepted neighbourhood formulas
  and inverses (`SBA5R4BoundaryLocal`, `…Outside`, `…Cone`, `SBA5R4JunctionInverse`), extended from strict phase intervals to the endpoints
  by the pinned endpoint agreements (`local_formula`/`cone_formula`/`outside_formula` at the phase endpoints).
If `Compat` is a global condition on the whole overlap of sources (not local near `x`), first prove a localisation lemma (`Compat` holds iff
it holds near every point of the overlap) from the groupoid's locality, and use it; state which in `PLAN.md`.
New modules ≤ 300 lines each (`SBA5R4CommonLocal`, `SBA5R4CommonOutside`, `SBA5R4CommonCone`, `SBA5R4Final`); cumulative throwing audit
`SBA5AuditR4c`; `REPORT.md`, `HANDOFF.md` after each module. If a case is false, write the counterexample and continue with the others.
Final message (≤ 20 lines): status per case, official exit codes, exact hypothesis list of the final theorem, `HANDOFF.md` path.
