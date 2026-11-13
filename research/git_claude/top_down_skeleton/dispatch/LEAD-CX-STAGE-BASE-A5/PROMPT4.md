# LEAD-CX-STAGE-BASE-A5, continuation 3 (lead: Claude, 2026-11-13): lead decision — rebuild the base from the certified atlas

Accepted by the lead's gate `AcceptStageBaseA5Residual` (commit `ce59fe1b4`): `collarOpenness_holds`,
`collarResidualTargetR2_iff_compatibility`, your diagnosis `BLOCKER_RESIDUAL_R2.md` and the repair candidate `CertifiedRawAtlas` /
`certifiedRawAtlas_of_A1` (from the SAME frozen A1).
Lead decision (interface revision of YOUR OWN base and residual, authorized): build the off-seam base from the CERTIFIED atlas.
`stageBaseTarget` only asks for SOME `StageBase` with seam collars, so this changes no frozen consumer of other scopes. Do:
1. `SBA5BaseR3.lean`: `baseOfA1Certified` built from `certifiedRawAtlas_of_A1` (keep the certificate in the TYPE until the base is built;
   never forget it through `Nonempty`/`Classical.choice` of the weak type).
2. `SBA5GapR3.lean`: freeze `CollarResidualTargetR3` = the R2 residual with `BaseR2.baseOfA1` replaced by `baseOfA1Certified`
   (sha256 in `GAP_FREEZE_R3.sha256`); then prove it: (b) parent-chart/base-chart compatibility via `raw_transition_to_selected_base`
   and the certificate (every raw chart is one of the A1 shapes or a canonical block chart); (c) child-chart/base-chart compatibility via
   `SBase.childChart_normal_compat` / `child_normal_transport_compat` for the NormalChart case and the other shapes case by case.
3. `SBA5AssemblyR3.lean`: `stageBase_of_leavesR3` with hypotheses EXACTLY `SBase.A1`, `SBase.A4`, the R2 parent-collar Props
   (`pcollA2TargetR2`, `pcollCornerSmoothTarget`, `pcollA3OutsideTarget`, `pcollA3JunctionTargetR2`, `pcollParentHalfTargetR2`) — no residual;
   and `smoothStage_of_leavesR3` composing with `smoothStage_of_seams` and `singleSeamRoundingTarget_holds`.
Note: `pcollCornerSmoothTarget`, `pcollA3OutsideTarget`, `pcollParentHalfTargetR2` are now PROVED (lead gate `AcceptPCollSmooth`, scope
`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_parent_collar_smooth`); if its objects are on your path, also state
`smoothStage_of_A2_and_junction` with only `pcollA2TargetR2` and `pcollA3JunctionTargetR2` left as hypotheses (probe first; if not on your
path, say so). Same boundaries (prefix `SBA5`, output cap 8 KB, three strikes per module; an unresolved step is a reason to TRY, not to end
the run). Audit, `REPORT.md`, `HANDOFF.md`. Final message: exact hypothesis lists, official exit codes, `HANDOFF.md` path.

Environment note (lead): the parent-collar smoothness objects and the parent-collar review objects are now on your LEAN_PATH; `PCSSmooth`, `PCSOutside`, `PCSPlug` import together with `SBA5AssemblyR2` (lead probe `dev/probe/LeadPCS.lean`, run 056, exit 0).
