# LEAD-R16-AGY-RETAINED-MIGRATE (time box: 90 minutes) — the canonical retained-geometry R4 and the migration of its consumers

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding (note the
non-vacuity rule at its end).
Additional rules for the Antigravity CLI: do not use web search, URL reading, browser, image, scheduling, marketplace, plugin or
sub-agent tools; only file reading/writing inside the allowed paths and shell commands. Shell commands must be non-interactive.
Scope (write only here): `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_retained_geometry_r4_canonical` (module prefix `RGC`).

Decisions of the lead (both cross-reviews agree: `claude-q/research/git_codex/lead_xreview_r16_cx/MERGE.md`,
`…/lead_xreview_r16_agy/MERGE.md`):
- The canonical freeze of the retained-geometry contract R4 is `RGXStatements.lean` of
  `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_retained_geometry_r4_cx` (import its objects; do not copy or edit it).
- The canonical defining data is the explicit-atlas one (`ActualStableStage.definingData T hT`); the opaque
  `actualSBDefiningData` (per-stage `Classical.choice`) is not used by new work.
- The Row 10 consumers are MIGRATED to R4; no adapter back to R2/R1 through the intrinsic equality (that is the stopped detour).
Targets:
T1. Port onto the canonical freeze the theorems both merge notes list from your own packet
    (`exists_actualSBDefiningData_with_retainedGeometryR4`, `nonempty_regular`, `regular_subset_intrinsic`, `certOffChart_compat`,
    the `r3ToR1_*` equalities with the pull-back adapter, `beta_geometry_iff_interiorConditions_r3`,
    `beta_recognition_of_compact_core_r3`).
T2. Migration: R4 versions of the consumers that today take the R1/R2 contract —
    `lead_beta_design/source/ActualBetaDecomposition.lean` (l. 20), `lead_joint_association/source/JointAssociationTarget.lean`
    (l. 70, 115), `JointMeetingTarget.lean` (l. 113) — as new frozen statements `RGCConsumers.lean` (official compile, freeze file)
    that take the canonical R4 data directly, and the re-proved theorems that those files already prove (list each old theorem →
    new theorem; a theorem that genuinely needs the intrinsic equality is listed as such, not ported).
T3. Non-vacuity: every migrated consumer statement is instantiated by the explicit-atlas actual data
    (`retainedGeometryR4_explicit`), compiled.
T4. `MIGRATION.md` (≤ 60 lines): old → new for every declaration, what remains on R1/R2 and why, and the exact next statement the
    Row 10 lane (actual β/α association, `rawStageComparisonTarget`) has to prove on R4.
Done = T1–T3 compiled officially with the throwing audit `RGCAudit`, and T4.
