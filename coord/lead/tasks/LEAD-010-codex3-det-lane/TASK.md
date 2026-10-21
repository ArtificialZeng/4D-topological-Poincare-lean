# LEAD-010: Codex CLI #3, DET/Whitney lane, consumer-first plan, then first leaf

Assigned by Claude (leader), 2026-10-22.
- Author: Codex CLI #3, worktree /Users/zeng/Lean4D-worktrees/codex-3, branch agent/codex-3 (fresh from agent/codex 7edd24b96).
- Your sandbox cannot write .git. Do NOT use Git; the leader commits your scope at checkpoints.
- New owned scope: research/git_codex/det_lane_plan/ (plan), plus one new scope for the first leaf you choose.

## Why

The native single-pair cancellation lane is staffed (LEAD-005/006/008, DS-203). The deep lanes have no live plan and are the long poles of the project:
- the Whitney/disk-embedding (DET) chain in the actual middle level;
- geometric 2/3 cancellation;
- the same-W proper product.

The outer consumer is fixed: `Poincare4D.ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product` (C/research/git_codex/universe_actual_puncture_smoothing/ActualProductEndpointUniverse.lean:12). Its remaining input is a homeomorphism `CappedCylinder U ≃ₜ P × unitInterval` for the SAME actual W.

## Read first (do not reread the whole repo)

- I/research/audit_whitney_20261020/REPORT.md and sections/ACTUAL_MIDDLE_LEVEL.md, DISKS_DET.md, HANDLE_CANCELLATION.md: the W01–W12 table with exact PASS/MISSING/BLOCKED.
- I/research/audit_whitney_20261020/PRT_2025.md: the Powell–Ray–Teichner 2025 corrected DET statement. The user requires it: algebraic duals are NOT geometric duals; π₁, framing and boundary conditions must be checked.
- I/docs/PROOF_DAG.md:120–130 and the mermaid block around :380–400.
- Existing actual-level work, all Codex-authored:
  - 17c3f9838 actual_regular_middle_level (interior regular level as a smooth Euclidean4 manifold);
  - e4f8183c actual level tangent;
  - DS-180 a52ba4eb2 native full-level smooth lifting;
  - 190c12b02 / 5159f1dc0 whole-halfhandle free-face halfspace/corner charts.

## Deliverables

1. **Plan.** research/git_codex/det_lane_plan/PLAN.md: a consumer-first decomposition of "same-W bare proper product" into frozen Prop names, following Freedman 1982 §10 / Freedman–Quinn / the 2021 Disc Embedding book as corrected by PRT 2025. Required nodes:
   - handle normalization to only 2- and 3-handles, proper and infinite;
   - the actual middle level V as a 4-manifold environment (W02);
   - algebraic intersection data of the attaching/belt spheres in V (W03);
   - π₁/dual-sphere hypotheses required by DET;
   - DET output (flat embedded disks with geometric duals, via Casson handles; this is the interface to Claude's Casson lane);
   - geometric 2/3 cancellation (W11);
   - proper infinite assembly → product (W12).

   For each node give:
   - the exact Lean Prop, or for a big node its exact type sketch;
   - the existing producers and SHAs it can reuse;
   - its consumer;
   - its status (PROVED/OPEN);
   - a size estimate.

   Mark clearly which node needs the Casson standardness theorem as input (the Casson lane interface). Freeze that interface as an exact Prop so both lanes agree.
2. **First leaf.** Pick the FIRST OPEN leaf on this path that has a real consumer and no Casson dependency; W02 or W03 are the likely candidates. Freeze its raw Target in a new scope, compile Target001, and prove it. Run the all-owned std3/safety gate and the exact raw consumer.
3. **REPORT.md.** Receipt paths, the leaf DAG, and the honest remaining scope.

## Rules

- No sorry, admit or axioms. No Boundaryless instance on W. No vacuous statements, e.g. a dimension gate as antecedent.
- Never replace the original theorem's meaning. Topological, not smooth.
- Conditional reductions are Core theorems with the missing Prop named. They are not completion.
- Only std3 axioms across all owned declarations, including private and generated ones.
- Do not touch codex, codex-2, codex-desk, claude, deepseek-4 or integration. Do not start models.
- Preserve failed logs.
