# Freeze — CL-ACTUAL-STAGE-NEGATIVE-CORNER

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`.

`Poincare4D.ActualStageNegativeCornerNext.stageNegativeCornerTarget` holds, for every `T : LevelTree` and `N : ℕ`:
```
positiveBoundary T N ∩ negativeFace T N = stageRootMark T N '' torusBoundary (T.kinkCount 0 (rootVertex T))
∧ ∀ a, stageRootMark T N a ∈ positiveBoundary T N ↔ ‖(a.2 : Plane)‖ = normalRadius
```
- Both statements are the contract's literal shape.
- `positiveBoundary` and `negativeFace` are root's frozen definitions (`StageMappingCylinderTarget`, freeze
  `81ac6b6de`, source sha `c26c15d4…`, which matches root's `FREEZE.json`).
- No new premise. The raw consumer is `exactRaw`.
