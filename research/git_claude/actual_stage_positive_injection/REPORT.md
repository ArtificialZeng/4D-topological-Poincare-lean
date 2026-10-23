# REPORT — CL-ACTUAL-STAGE-POSITIVE-INJECTION

Contract: integration `ee7d874f6`, `coord/lead/tasks/CL-ACTUAL-STAGE-POSITIVE-INJECTION/TASK.md`. Author: Claude-Q, branch
`agent/claude-q`, exclusive scope `research/git_claude/actual_stage_positive_injection/`.
Commits: ACK `20f47d0f0`, freeze `2dddb01a8`, proof `6898962dc`, then this report/handoff.

## Result

The frozen target `Poincare4D.ActualStagePositiveInjectionNext.stagePositiveInjectionTarget` (sha `93b59621`) is
PROVED: `Poincare4D.ActualStagePositiveInjectionProof.stagePositiveInjectionTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`, and it is compiled through the frozen `@exactRaw` (raw sha `f6af8d2d`).

For EVERY original `T : LevelTree` and `N : ℕ` (`N = 0` and zero-kink nodes included):

`Set.InjOn (ActualFiniteStageRays.actualRay T N) {p : PositiveBoundary T N × unitInterval | p.2 ≠ 0}`.

`actualRay`, `PositiveBoundary` and every definition used are root's SEALED ones (`f6be9c053`); no ray is recreated.
There is no injection, avoidance, seam-reconstruction, compatibility, MC, chart or framing premise. This discharges
`StageRayData.positive_injective` for the full original finite Stage mapping cylinder (freeze `1f97ff261`).

**Specification note (name only).**
- The contract writes `Function.InjOn`. This Mathlib has no such constant: Target-001 failed with
  "Unknown identifier `Function.InjOn`", and Raw-001 failed because it depends on Target-001; both receipts are kept.
- The frozen target uses Mathlib's `Set.InjOn`, the same notion as root's `globalRay_injOn_positive`. Otherwise the
  statement is verbatim; nothing is weakened or strengthened.
- No mathematical defect was found.

## Route

1. **Reduction.** Root's `piece_cover` writes both base points as `indexIn i a` and `indexIn j b`, and
   `actualRay_local` turns the rays into `stageBlock d v (localRay d v (a,s))`. Order the levels `d ≤ e`; the other
   case is symmetric.
2. **Same level** (`same_level`, then injective `stageBlock`). `localRay_inj` gives `a = b` and `s = t`:
   - below the top, `localRay = globalRay ∘ cutLift` (`localRay_cut_eq`), then root's `globalRay_injOn_positive`;
   - at the top, `localRay = blockRay ∘ positiveLift` (`localRay_top_eq`), then my `blockRay_inj_positive`.
3. **Adjacent level** (`adjacent_level`, then canonical `adjacent_block_equal_iff` via `nodeBlock_eq_of_stage`). One
   `a₀` has parent ray value `explicitAttachMap a₀` and child ray value `correctedMark a₀`.
   - The parent's level `d < N` is non-top. My `parent_reconstruct` gives a rim `c` with
     `a.val = explicitAttachMap c` and `a₀ = radialMark s c`.
   - The child, top or not: `child_global_reconstruct` or `child_block_reconstruct` gives a rim `u` with
     `b.val = correctedMark u` and `a₀ = radialMark t u`.
   - `clock_unique` gives `s = t` and `c = u`.
   - Root's `complete_corrected_seam` at `c` gives equal Stage base points, so `Subtype.ext` applies.
4. **Far levels** (`e ≥ d+2`) never meet (`far_levels`).

No global avoidance is used; that remains root's.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| StagePositiveInjectionTarget | -002 exit 0, 0 warnings (-001 exit 1, kept) | 93b59621 | 23e448a7 |
| StagePositiveInjectionRaw | -002 exit 0, 0 warnings (-001 exit 1, kept) | f6af8d2d | 0bc355f4 |
| StagePositiveInjection | -001 exit 0, 0 warnings | fedaeb36 | a5c19144 |
| GateStagePositiveInjection | -001 exit 0, 0 warnings | d2f13e95 | 4c400559 |

- Environment sha `589e4a97…`: own objects, then my sealed reconstruction objects, then root's COMMITTED `f6be9c053`
  environment verbatim (47 entries).
- Every supplier pinned by my reconstruction and parametric-seam scopes resolves to the SAME olean path and sha256
  here.
- `SUPPLIER_PINS.json` pins 16 supplier objects. Each research-scope supplier object matches the olean sha of a
  committed receipt, including root's `StageRaySeam-001`, `StageRayPieces-002`, `StageRayPasting-003`,
  `StageRayOverlap-003`, `StageRaySpine-003`, `GlobalPortCylinder-002` and `CorrectedFiniteConsumers-002`, all in
  `f6be9c053`.

Gate results:
- **ALL8** (private 0, generated 0): every owned declaration has TRANSITIVE std3 axioms. No owned axiom; no unsafe,
  partial or implementedBy declaration.
- Producer closure: 82,784 constants.
- **USES**:
  - root's `actualRay`, `actualRay_local`, `piece_cover`, `localRay`, `cutLift`, `positiveLift`, `radii` and
    `globalRay_injOn_positive`;
  - my `parent_reconstruct`, `child_global_reconstruct`, `child_block_reconstruct`, `clock_unique` and
    `blockRay_inj_positive`;
  - `same_level`, `adjacent_level`, `far_levels` and `nodeBlock_eq_of_stage`;
  - `adjacent_block_equal_iff`, `complete_corrected_seam` and `isClosedEmbedding_stageBlock`.
- Imported sealed: `StageRayPieces`, `StageRayPasting`, `StageRayOverlap`, `StageRaySpine`, `StageRaySeam`.
- The gate THROWS on any imported `StageSpineSeam*` or `StageRayAway*` module; neither was read or imported.
- Collaring-type names:
  - frozen-target closure: 168, all in closure(root's sealed `actualRay`) ∩ closure(canonical `nodeBlock`);
  - producer closure: 168, all via `nodeBlock`;
  - owned direct references: 0.

  This is the refined clause of my successor gate (`277c1cada`), required because the target names root's `actualRay`,
  whose definition reaches `nodeBlock` through `rayCompatible`.

Development: 3 probe runs, all archived (see `PROBE_PROVENANCE.md`).

## Remaining and OPEN

- **Root.** `StageSpineSeam`/`StageRayAway` (avoidance) and the final assembly of the full finite Stage MC
  (`finiteStageMappingCylinderTarget`).
- **OPEN.** Prescribed framing/smooth Kirby structure, Lemmas 4.3–5.1, infinite Casson, Whitney/DET and the product.

The original theorem is incomplete. There is no completion percentage.
