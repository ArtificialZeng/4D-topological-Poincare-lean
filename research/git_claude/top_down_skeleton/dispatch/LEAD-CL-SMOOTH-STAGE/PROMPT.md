# LEAD-CL-SMOOTH-STAGE (lead: Claude Opus 5.5, 2026-11-13): does `SmoothStage T m` exist, and how — design and statement freeze

You are Claude (Fable 5.2), working as a design author under the lead of the Lean 4.35.0 formalization of Freedman's
proof of the 4-dimensional topological Poincaré conjecture (Freedman 1982, J. Differential Geom. 17). Non-interactive run:
nobody answers questions; when blocked, write `HANDOFF.md` and stop. You were given this task because it blocks rows 3–8 of
Theorem 5.1 and a Codex worker could not design it.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_smooth_stage`. Everything else on this machine is read-only.
  No Git commands that change state, no installs, no network, no environment or configuration edits, no sub-agents, no other sessions.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official; receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe; iterate there first). Caps 240 s / 8 GiB per module: split modules.
  The environment is prepared and tested: `dev/probe/Imp.lean` imports `SpinesR3Target`, `SpinesR3Instances`, `PlacementSanityR3`,
  `Poincare4D.FiniteOrientationTransitions` (run 001 exit 0); `ThreeStageSmoothAtlas.*` is reachable through `PlacementSanityR3`.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Every audit you write must walk the constant closure of every delivered root and throw on any
  unknown constant (Lean 4.35's `collectAxioms` silently skips unknown constants).
- Three strikes: three failed official builds or fifteen failed probes per module, then stop that module and record why.
- The original theorem is INCOMPLETE. Report exactly what is proved; never present a conditional statement as unconditional.

## The problem
`PlacementContractR3.SmoothStage T m` (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3/source/PlacementGeometryR3.lean`, line 38)
asks for a `ChartedSpace (EuclideanHalfSpace 4)` on the corrected `Stage T m` (subspace union of the literal `nodeBlock` images),
`IsManifold (𝓡∂ 4) ∞`, model boundary = `physicalBoundary T m`, and for every block and label a `PartialDiffeomorph` whose source is
exactly `ThreeStageSmoothAtlas.blockSrc i` and whose values are the literal block maps. `GeometricTower` and `SBDefiningData` contain
it. The rows 3–4 design (`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_thm51_rows34/REPORT.md`, by you in an earlier
session) found: no `SmoothStage` term exists for any tree, so nothing can be fed to the row-4 targets. A Codex worker tried the bounded
single-seam rounding statement and stopped BLOCKED: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row2_seam_rounding/`
(`PLAN.md`, `REPORT.md`, `HANDOFF.md`, `source/SeamSanity.lean` compiled): the parent-side inclusion on a fixed two-sided product
neighbourhood of the seam (all phase junctions and the closed normal rim) was never written; no explicit open U.
Relevant accepted work you should search by name in this environment's object directories (grep the sources next to them):
corrected seam smooth pieces (19 closed convex pieces, `common_outside`), closed normal seam `IsOpenEmbedding`, closed seam halfspace
charts (`radialWindow`), closed port transitions, the seam corner locus, the finite regular atlas with transitions, the smooth
compatibility specification (interior affine charts canonical; open gaps = concave corner tori and Stage seam corners; K4).

## Deliverables (in order; `HANDOFF.md` after each)
1. SATISFIABILITY FIRST. Decide whether `SmoothStage T m` as frozen can hold for a tree with at least one kink (m = 0 and m = 1).
   In particular: does `blockSrc i` contain boundary or corner points of the block at which the literal block map cannot be a
   restriction of a smooth half-space chart of ANY smooth structure whose boundary is `physicalBoundary`? If unsatisfiable, give a
   COMPILED refutation (a module deriving `False` from a `SmoothStage` term for an explicit tree) and a revised statement that the
   consumers (rows 3–8: `GeometricTower`, `SBDefiningData.finite_forward/inverse`, the row-4 targets of `lead_thm51_rows34`) can
   still use; freeze the revision in `SmoothStageR4Target.lean` (do not edit the frozen file of placement R3).
2. If satisfiable (or after the revision): the reduction design. Write in `PLAN.md` the explicit seam neighbourhoods (open U with
   formulas), the parent and child inclusion formulas on U (finish what the Codex `PLAN.md` left open), the rounding in fixed relative
   coordinates, and how the canonical block-interior charts plus finitely many disjoint seam neighbourhoods give the whole atlas.
   Freeze `singleSeamRoundingTarget` and `smoothStage_of_seams` (the reduction: every seam rounded ⇒ `SmoothStage T m`) in
   `SmoothStageTargets.lean` with a sanity module (inputs inhabited for a unary positive-kink tree; one deliberately false variant
   rejected by an archived probe).
3. Prove what is bounded: the reduction `smoothStage_of_seams` if it is at most ~600 lines; otherwise a PROOF_DAG.md down to leaves
   with sizes and existing lemma names, marking which leaves a weaker prover could do from a precise statement.
4. Throwing audit, `REPORT.md` (exact statements, what is proved, what is open, risks), `HANDOFF.md`.
Final message: status per deliverable, official exit codes, `HANDOFF.md` path.
