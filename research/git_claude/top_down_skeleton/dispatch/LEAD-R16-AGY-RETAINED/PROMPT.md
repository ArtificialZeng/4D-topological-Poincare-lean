# LEAD-R16-AGY-RETAINED (time box: 90 minutes) — lead decision D7/D9: repair the retained-geometry contract and close it

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding.
Additional rules for the Antigravity CLI: do not use web search, URL reading, browser, image, scheduling, marketplace, plugin or
sub-agent tools; only file reading/writing inside the allowed paths and shell commands. Shell commands must be non-interactive.
Scope (write only here): `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_retained_geometry_r4_agy` (module prefix `RGA`).
Paired run: another model works on this same brief in the sibling scope `lead_retained_geometry_r4_cx`. Do not read it.

Decision of the lead (2026-11-21). In `integration/research/git_codex/lead_placement_contract_r3/source/PlacementGeometryR3.lean`
(l. 104–116) the structure `RetainedGeometry` pins `regular` by `regular_eq : regular = {x | ∃ c : OpenPartialHomeomorph
(EuclideanHalfSpace 4) D.K, x ∈ c.target}` (the intrinsic manifold locus of `D.K`). To inhabit it one must prove that NO collapsed
end has a half-space chart — the statement that drove the Whitehead / Loop-theorem / Moise lanes — and no consumer reads the
characterisation (analysis: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_critical_path_20261121_agy/DEFECTS.md`, DEFECT #7 and #9; verify the claim yourself, do not trust it). The lead
replaces the intrinsic characterisation by the explicit set: `regular = (D.q '' D.limitSet)ᶜ` (the off-limit set). The frozen R3 file
is not edited; you write revision R4 in your scope.
Targets:
T1. `RGAStatements.lean` (frozen, official compile, `STATEMENT_FREEZE.sha256`): `RetainedGeometryR4` = the R3 structure with ONLY
    `regular_eq` changed as decided, every other field verbatim; the R4 versions of every R3 statement that mentions
    `RetainedGeometry` or `SourcePlacement.smooth_regular` (in particular the source Theorem 5.1 target `sourceTheorem51TargetR3`
    → `…R4`). `RGAConsumers.md`: the list, with file:line, of every use of a `RetainedGeometry` field or of `smooth_regular`
    anywhere under `integration/research` (your own grep); for each, whether it survives the change unchanged.
T2. `retainedGeometryR4_actual : Nonempty (RetainedGeometryR4 (actualSBDefiningData T hT))` with NO hypotheses beyond those of
    `actualSBDefiningData`, from the proved off-limit smooth atlas
    (`integration/research/git_codex/lead_casson_actual_off_limit_smooth_atlas`, REPORT-20261119) and the retained chart family
    packets (`lead_casson_actual_retained_chart_family`, `…_retained_stable_cover`, `…_stable_stage_compat`, `…_sb_defining_data`).
T3. Adapters for the interface drift (DEFECT #9): `PlacementContractR3.SBDefiningData T → PlacementContract.SBDefiningData T` and
    from the R4 source placement to `PlacementContractR2.SourcePlacement G`, exactly as the consumers
    `lead_joint_association/source/JointAssociationTarget.lean` (l. 70, 115), `JointMeetingTarget.lean` (l. 113) and
    `lead_beta_design/source/ActualBetaDecomposition.lean` (l. 20) need them; a consumer theorem re-stated with the R4 input and
    proved through the adapter (one real instance, not a toy).
T4. `RGASanity.lean`: the explicit `regular` is open in `D.K` and contains `D.Retained`; `REVIEW_NOTE.md` (≤ 40 lines): what an
    independent reviewer must check to accept R4 as the replacement of R3 (the other model will review it).
Done = T1–T4 compiled officially with the throwing audit `RGAAudit` (exact types, closure axioms). If T2 needs a fact that the
off-limit packets do not give, deliver the compiled reduction with that fact frozen by name.
