# Freeze — CL-ACTUAL-FINITE-STAGE-ATLAS

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, axioms
`[propext, Classical.choice, Quot.sound]`. Hashes are in `TARGET_FREEZE.json`; the generator is `spec/gen_target.py`.

**Final target** `Poincare4D.ActualFiniteStageAtlasNext.finiteStageAtlasTarget`. It is the contract's exact shape and
takes no input:
```
∀ (T : LevelTree) (N : ℕ) (x : Stage T N),
  ∃ e : OpenPartialHomeomorph (Stage T N) (EuclideanHalfSpace 4),
    x ∈ e.source ∧ HalfSpaceBoundaryRestriction.Compatible e (retainedStageBoundary T N)
```
`Stage` and `retainedStageBoundary` are root's literal definitions (`ActualCorrectedInfiniteCasson.Stage`, and
`ActualStageRetainedBoundary.retainedStageBoundary` from proof `d6dc3bf60`), imported through root's frozen
`StageStarTarget`.

**Interim conditional** `finiteStageAssemblyTarget := starNeighborhoodTarget → finiteStageAtlasTarget`. Its only
input is EXACTLY root's frozen star target (freeze `30dac370c`, source sha `3796741a…`), unchanged. It is not final
acceptance.

Raw consumers: `exactRaw` for the final target and `exactConditionalRaw` for the interim one.

At freeze time root has compiled its star target, raw, map and open files, but has no proof of
`starNeighborhoodTarget`.
