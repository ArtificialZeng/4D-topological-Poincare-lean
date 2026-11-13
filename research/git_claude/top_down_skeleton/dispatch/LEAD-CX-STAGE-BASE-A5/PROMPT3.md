# LEAD-CX-STAGE-BASE-A5, continuation 2 (lead: Claude, 2026-11-13): discharge `CollarResidualTargetR2`

Your delivery is accepted by the lead's gate `AcceptStageBaseA5R2` (`stageBaseData_of_A1R2`, `stageBase_of_leavesR2`, commit
`e38dc83bf`). The only residual is your frozen `SBA5.R2.CollarResidualTargetR2` (`SBA5GapR2.lean`): given the corner-smoothness, outside-A3
and junction-A3 (R2) Props, for every seam a choice of halves `H`, parent charts `Q` and collar openness `O` with (i) every parent chart
compatible with every base chart of `BaseR2.baseOfA1`, (ii) every child chart compatible with every base chart.
Prove it (`SBA5ResidualR2*.lean`, each officially compiled; theorem `collarResidualTargetR2_holds : CollarResidualTargetR2`), splitting:
(a) the phase-window openness `CollarOpenness` (from the accepted A4 open embeddings `a4_child_topology`, the A0 open-embedding lemmas
`SSLeafCarrier.isOpenEmbedding_offSeamMap`, and the parent-collar homeomorphism `pcollCornerHomeo_holds`);
(b) parent-chart/base-chart compatibility: on overlaps away from the seam the base charts are the A1 block charts and the canonical interior
charts, and the parent chart is the block chart composed with the parent collar; compatibility reduces to smoothness of the collar in block
coordinates (the corner-smoothness and outside-A3 hypotheses) — prove the reduction;
(c) child-chart/base-chart compatibility from A4 (`SBase.a4_holds` now PROVED in `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_stage_base_blocks`,
its `SBaseChildCompat`) — objects of that scope are on your path (probe first).
Then `stageBase_of_leavesR3` with the residual REMOVED from the hypotheses. Same boundaries (prefix `SBA5`, output cap 8 KB, three strikes per
module; an unresolved step is a reason to TRY, not to end the run). Re-run the audit; `REPORT.md`, `HANDOFF.md`. Final message: the exact
hypothesis list of the final theorem, official exit codes, `HANDOFF.md` path.
