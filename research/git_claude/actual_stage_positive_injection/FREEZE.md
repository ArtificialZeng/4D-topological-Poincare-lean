# Freeze — CL-ACTUAL-STAGE-POSITIVE-INJECTION

Built by `environment/build.py`: Target-002 and Raw-002, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`.

`stagePositiveInjectionTarget := ∀ (T : LevelTree) (N : ℕ),
  Set.InjOn (ActualFiniteStageRays.actualRay T N) {p : PositiveBoundary T N × unitInterval | p.2 ≠ 0}`.
It uses root's SEALED `actualRay` and `PositiveBoundary` (`f6be9c053`), unchanged.

**Name resolution (receipts kept).**
- The contract writes `Function.InjOn`. Target-001 failed with "Unknown identifier `Function.InjOn`", and Raw-001
  failed because it depends on Target-001.
- This Mathlib has only `Set.InjOn`, the same notion root uses in `globalRay_injOn_positive`. The statement is
  otherwise verbatim; nothing is weakened or strengthened.

No new premise and no success input. The raw consumer is `exactRaw`.
