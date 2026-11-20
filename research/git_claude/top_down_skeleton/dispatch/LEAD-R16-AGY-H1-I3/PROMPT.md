# LEAD-R16-AGY-H1-I3 (time box: 100 minutes) — H1 improvement 3: the chain to `i3GeometryW R`

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding.
Scope (write only here): `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i3_chain_r16_agy` (module prefix `I3A`).

Frozen target: `i3GeometryW (R : OriginalRealization U) : Prop := improvementGeometry R 2 (seqProg (stepW i3Allowed))`
(`claude-q/research/git_claude/lead_h1_handle_leaf/source/H1HandleTargetR2.lean`; consumer `improveTargets_of_geometry` in
`lead_h1_i2_geometry`). Proved so far (integration): the handle model `handleNeatTargetR2_holds`; I3a
`finite_original_side_homotopies_in_band` (`lead_h1_i3_finite_deformation`); I3b `finite_original_side_disks_in_band`
(`lead_h1_i3_disk_source`; note its warning: a continuous disk with the literal boundary need not be embeddable); the marked
attaching circle normal field (`lead_h1_i3_original_relative_annular_normal_field`, REPORT-20261119); unfinished WIP of the ambient
extension in `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h1_i3_original_marked_ambient_extension` (its task record:
`integration/coord/resumptions/20261118-return/20261118T202011Z/H1-I3-original-marked-ambient-extension/TASK.md`). You may copy
that WIP into your scope and continue it there.
Targets:
T1 (first 20 minutes). `LANE_STATUS.md` and `CHAIN.md`: the complete list of statements still needed between the proved results
    and `i3GeometryW R` — each with its exact proposed Lean statement, which `HandleSiteR2` fields or `InvUpTo 2` clauses it
    feeds, and a size class. Include the π1 effect of the 2-handle batch (which library theorem gives it, or that none exists).
T2. Freeze the missing statements in `I3AStatements.lean` (official compile) and prove the compiled reduction
    `i3GeometryW_of_leaves`.
T3. Prove leaves, RISKIEST FIRST (expected: the embedded transverse 2-disk site with exact admissible boundary data, i.e. the
    step after the ambient extension). Every leaf proved unconditionally counts; stop a leaf only at its strike limit.
Done = T1, T2 and at least the riskiest leaf either proved or reduced to a smaller frozen statement with a compiled reduction,
plus the audit module `I3AAudit`.

Additional rules for the Antigravity CLI: do not use web search, URL reading, browser, image, scheduling, marketplace, plugin or
sub-agent tools; only file reading/writing inside the allowed paths and shell commands. Shell commands must be non-interactive.

Paired run: another model works on this same brief in the sibling scope `lead_h1_i3_chain_r16`. Do not read that scope; the lead compares the two results.
