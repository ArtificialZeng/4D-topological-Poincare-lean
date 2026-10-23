# HANDOFF — CL-ACTUAL-STAGE-POSITIVE-INJECTION

Status: **DONE (author-compiled).**
- ACK `20f47d0f0`, freeze `2dddb01a8`, proof `6898962dc`; this handoff commit follows.
- Gate-001: ALL8, std3, `@exactRaw`, zero warnings; root's avoidance modules are not imported.

## Consumer API (for `StageRayData.positive_injective`)

Import `StagePositiveInjection` from this scope's `objects/`. For the `LEAN_PATH`, see `environment/environment.json`:
own objects, my reconstruction objects, then root's committed `f6be9c053` environment verbatim.

- `ActualStagePositiveInjectionProof.stagePositiveInjectionTarget_holds T N :
  Set.InjOn (ActualFiniteStageRays.actualRay T N) {p | p.2 ≠ 0}`.
- Helpers:
  - `localRay_cut_eq` / `localRay_top_eq`: root's `localRay` unfolded;
  - `localRay_inj`: positive-time local injectivity;
  - `ordered_collision`: for levels `d ≤ e`, colliding positive-time local rays have the same Stage base point and
    time.

Name note: the contract's `Function.InjOn` is Mathlib's `Set.InjOn` (Target-001 receipt kept).

## Open

Root: avoidance (`StageSpineSeam`/`StageRayAway`) and the final Stage MC assembly. OPEN: framing/smooth Kirby, 4.3–5.1,
infinite Casson, Whitney/DET, the product. No push. No agents or other models.
