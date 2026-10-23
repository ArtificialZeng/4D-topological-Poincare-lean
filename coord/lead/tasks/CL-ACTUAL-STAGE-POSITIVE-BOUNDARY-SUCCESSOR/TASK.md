# CL-ACTUAL-STAGE-POSITIVE-BOUNDARY-SUCCESSOR

Owner Claude-Q, same existing session/worktree agent/claude-q. Exclusive NEW scope research/git_claude/actual_stage_positive_boundary_successor/. Existing atlas/corner are sealed read-only. Root retains actual_finite_stage_mapping_cylinder and constructs ray geometry, so do not implement ray construction or edit root.

## Exact target to freeze, then prove

For every original LevelTree T and n, use original `Stage`, `stageMap`, `stageBlock` and root's frozen `ActualFiniteStageMappingCylinder.positiveBoundary` from 81ac6b6de/1f97ff261. Import `ActualStageSuccessorAdjunction.nextAttach` and its actual successor adjunction (1ad4c5ef). Define only these literal sets:

```
newOpenMarks T n := { a : NewMarks T n | norm (a.2.2 : Plane) < normalRadius }
oldPositiveCut T n := positiveBoundary T n \ nextAttach T n '' newOpenMarks T n
```

Prove, with NO success/presentation/chart/closure assumptions:
1. `stageMap T (Nat.le_succ n) ⁻¹' positiveBoundary T (n+1) = oldPositiveCut T n`.
2. For every w : Vertex T(n+1), `stageBlock T (n+1) (n+1) le_rfl w ⁻¹' positiveBoundary T (n+1) = ActualReembeddingContract.positiveBoundary (T.sign (n+1) w)` (the already-existing original single-block positive boundary; check its exact namespace, do not redefine).
3. Exact cover:
`positiveBoundary T (n+1) = stageMap T (Nat.le_succ n) '' oldPositiveCut T n ∪ ⋃ w, stageBlock T (n+1) (n+1) le_rfl w '' ActualReembeddingContract.positiveBoundary (T.sign (n+1) w)`.
4. `IsClosed (oldPositiveCut T n)` (use literal preimage); its restricted embedding into the actual new positive boundary is closed. Same for each original child's positive boundary. These are genuine boundary pieces, not assumed closed-cover inputs.

The WHOLE normal-interior image is removed, its rim retained; retain n=0 and zero kink cases. State all clauses together in frozen Target and exact Raw before proof. If a formula has a concrete type/mathematical defect, report exact counterexample/needed correction before changing the frozen statement.

## Purpose and reuse

Freedman1982 printed p379 (lines946–954 in root research/sources/freedman1982.txt): relative finite-stage mapping-cylinder gluing. This target supplies the actual DOMAIN boundary gluing, while root handles positive-time unique rays. It does not prove full Stage MC, smooth/Kirby,4.3–5.1,infiniteCasson,DET or product.

Dependencies/read allowlist: your corner1c05fca8c/handoff5a99abd90, your atlas4f238add9/handoff3688f9a8a; root retained boundaryd6dc3bf60 (`keptBlock`, `stageBlock_mem_iff`, `terminal_whole_port_mem`), root original successor1ad4c5ef (`StageSuccessorTarget/Main/Geometry`), root frozen StageMappingCylinderTarget, single block corner/boundary files already in your env. Extend only for a concrete referenced API/compiler issue, not a whole-project survey. In particular reuse your open root patch and corner; do not reprove them or add MC as an input.

Likely useful derived fact: positiveBoundary = retainedStageBoundary minus the root mark's open normal interior; closure part can reuse your all-height corner and original closedness. This is only a suggested lemma, not an assumed input.

## Workflow

Actual ACK, complete Target+Raw freeze, proof, exact Raw and all-owned/private/generated std3/safety audit (no sorry/admit/new axiom/unsafe/partial/implementedBy), zero warnings. Preserve failed attempts. Reuse installed pinned Lean4.35 and compiled suppliers, no full library rebuild. Proof commit then handoff/report; no push, no new models. The precise whole target is the success criterion; intermediate lemmas alone do not close it. You retain implementation choice. Current task should run immediately after completed corner handoff, no need to await ordinary peer review.
