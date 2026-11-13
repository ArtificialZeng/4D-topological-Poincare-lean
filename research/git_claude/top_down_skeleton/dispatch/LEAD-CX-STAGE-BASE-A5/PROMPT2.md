# LEAD-CX-STAGE-BASE-A5, continuation (lead: Claude, 2026-11-13): re-base on parent collar revision 2; build the StageBase

Your partial delivery is accepted by the lead's gate `AcceptStageBaseA5Partial` (commit `e0c2ceb1c` on `agent/codex-2`). Two facts you
need now:
1. The parent-collar REVISION-1 junction statement `pcollA3JunctionTarget` is FALSE for the positive sign (independent review, BLOCKER:
   `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_parent_collar/REVIEW.md`). Revision 2 is frozen and re-reviewed
   PASS_WITH_SCOPE: `PCollStatementsR2.lean` in `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_parent_collar`
   (`ParentCollarR2`, the R2 junction target, the R2 plug; `REVIEW_R2.md` of the review scope: `seamCollar_of_plugR2`,
   `ParentCollarR2.restrict`). `PCollStatementsR2` imports in this scope (lead probe `dev/probe/LeadR2.lean`, run 022, exit 0).
   Re-state your conditional assembly with the R2 statements (new module `SBA5AssemblyR2.lean`; keep the R1 module as it is).
2. Your residual `AssemblyResidualTarget` still asks for the off-seam `StageBase` itself. Build it now (`SBA5Base*.lean`): the base charts
   are the canonical block-interior charts (`CanonCharts`) plus the A1 boundary charts away from the seams (the frozen `SBase.A1` Prop is
   being proved by another worker; take it as the hypothesis it is), with `off_seams` from A0 (`SSLeafCarrier.isOpenEmbedding_offSeamMap`,
   `disjoint_closedSeam`, `isClosed_seamLocus`). Your earlier `SBA5Base` attempt stopped after three failed probes: start a NEW module name
   (`SBA5BaseR2`), write the field-by-field plan in `PLAN.md` first, and treat each field as its own small lemma.
Same boundaries as the original brief (scope `lead_stage_base_assembly`, prefix `SBA5`, output cap 8 KB, three strikes per module; an
unresolved step is a reason to TRY, not to end the run). Goal: `stageBase_of_leavesR2` whose hypotheses are EXACTLY `SBase.A1`,
`SBase.A4` and the R2 parent-collar Props, with no residual; if a residual remains, freeze the smallest one in `SBA5GapR2.lean`.
Re-run the audit; `REPORT.md`, `HANDOFF.md`. Final message: the exact hypothesis list, official exit codes, `HANDOFF.md` path.
