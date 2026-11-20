# LEAD-R16-AGY-ROW4-REFREEZE (time box: 90 minutes) — lead decision D1/D2: repair the refuted Row 4 statements

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding.
Additional rules for the Antigravity CLI: do not use web search, URL reading, browser, image, scheduling, marketplace, plugin or
sub-agent tools; only file reading/writing inside the allowed paths and shell commands. Shell commands must be non-interactive.
Scope (write only here): `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_row4_refreeze_r16_agy` (module prefix `R4A`).
Paired run: another model works on this same brief in the sibling scope `lead_row4_refreeze_r16_cx`. Do not read it.

Facts (integration tree; verify each before relying on it). The frozen Row 4 design
`integration/research/git_claude/lead_row4_design/source/R4DStatements.lean` (l. 196–250) and its assembly `R4DAssembly.lean`
(`theorem42Strong_of` l. 275, `theorem44Strong_of` l. 361, `row4_of_leaves` l. 380) contain two statements now REFUTED:
- `subTowerTarget` / `SubTower.smooth` (ambient smooth embedding with exact closed branch image at the real rim):
  `Poincare4D.B7A.not_subTowerTarget` (`lead_b7a_pinned_counterexample/source/B7APinnedUnary.lean`), with
  `not_smoothEmbedding4_of_exact_branch_range`, `not_injective_of_halfSpace_bounds`;
- `Graft` at a depth-zero seam (`Graft.upper_eq` with `boundary_meet`): `Row4Design.not_nonempty_graft_of_root_seam`
  (`lead_b7b_exact_graft_boundary/source/B7BExactGraftBoundary.lean`).
Already compiled replacements exist: `Row4Design.TopologicalSubTower` (`lead_b7_topological_subtower`), the actual placement
`B7Theorem42Actual.actualPlacement` (`lead_b7_theorem42_actual_topological_placement`), the closed child collar compression
(`lead_b7b_seam_collar_compression`, `lead_b7b_pasted_branch_compression`), the topological graft paste (`lead_b7_topological_graft_paste`).
Decision of the lead (2026-11-21): (D1) the sub-tower leaf drops the ambient `smooth` field (the child keeps its own smooth stage;
block-interior smoothness may stay as a separate proved fact); (D2) `Graft.upper_eq` is replaced by upper containment through
collar-compressed child embeddings, as realised by the actual placement. The frozen files are not edited; you write revision R2 of
the Row 4 statements in your scope. Analysis for orientation (verify, do not trust):
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_critical_path_20261121_agy/DEFECTS.md` (DEFECT #1, #2, #8).
Targets:
T1. `R4AStatements.lean` (frozen, official compile, `STATEMENT_FREEZE.sha256`): the Row 4 leaf statements with ONLY the two
    repairs; every other leaf verbatim. `CHANGES.md`: old/new for each changed declaration and why the change is the smallest one.
T2. `R4AAssembly.lean`: `theorem42Strong_of`, `theorem44Strong_of`, `row4_of_leaves` re-proved against the repaired statements
    with the SAME conclusions as before (the conclusions of Theorem 4.2/4.4 strong forms and of Row 4 must not change; if a
    conclusion cannot be kept, stop and report exactly which clause needs the dropped field).
T3. `R4AInhabit.lean`: the repaired sub-tower leaf holds (from the topological sub-tower producer) and the repaired `Graft` is
    inhabited by the actual placement for the actual `P, J, C` (non-vacuity, and the two refutations above no longer apply);
    every hypothesis that remains is named.
T4. `LEAVES_AFTER.md` (≤ 40 lines): the Row 4 leaves after the repair — proved (theorem, file) / open (exact name), including
    `graftPi1Target`, `addendumSevenTarget`, `a9Target`, `geometricDualNegligibleTarget` — and `REVIEW_NOTE.md` (≤ 40 lines) for the
    independent reviewer (the other model).
Done = T1–T3 compiled officially with the throwing audit `R4AAudit`, and T4.
