# LEAD-R17-A9 Handoff

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_a9`
Module prefix / namespace: `A9Y` / `Poincare4D.A9Y`
Status: **REDUCED** (R2 supplier **PROVED** and READY FOR ADOPTION; negative R2 pin frozen record **REFUTED**; cont6 fixed-`joinedCore` positive reduction **REFUTED**; positive R2 pin frozen record **SURVIVES** off `joinSupport` and awaits a revised positive core track inside `joinSupport`).

All 15 modules in `source/` are ≤ 298 lines, contain zero forbidden tokens (`sorry`, `admit`, `unsafe`, `partial`, `implemented_by`, `native_decide`, `termination_by`, `axiom`), have latest official build exit 0 with matching source SHA-256, and are imported together in `A9YAudit.lean` (`build/A9YAudit-001.json`) with axiom closure `[propext, Classical.choice, Quot.sound]` only.

## 1. GATE ROOTS (PROVED, official build exit 0)

| Theorem (fully qualified) | Module | Receipt | Summary |
|---|---|---|---|
| `Poincare4D.A9Y.SeamRead` (def) | `source/A9YSeamRead.lean` | `build/A9YSeamRead-001.json` | T1 certificate beside frozen `SmoothStage` (both signs, every depth & port index) |
| `Poincare4D.A9Y.smoothStageWithSeamRead` | `source/A9YSupplierR2.lean` | `build/A9YSupplierR2-001.json` | T2 R2 supplier: `∀ (T : LevelTree) (m : ℕ), ∃ S : SmoothStage T m, SeamRead S` (exact binders of `SmoothStageLead.smoothStageTarget`) |
| `Poincare4D.A9Y.positivePinnedR2_seamRead`, `Poincare4D.A9Y.negativePinnedR2_seamRead` | `source/A9YPinsR2.lean` | `build/A9YPinsR2-001.json` | R2 canonical pins carrying `SeamRead` plus re-proved atlases, tori, empty-bend & standard-source obstructions |
| `Poincare4D.A9Y.c2_halfplane_quadratic_obstruction` | `source/A9YCurvatureObstruction.lean` | `build/A9YCurvatureObstruction-002.json` | Pure `C²` half-plane quadratic curvature-jump obstruction |
| `Poincare4D.A9Y.negativeMiddleAttachingSource_off_joinSupport`, `Poincare4D.A9Y.smoothGraph_middle_diff_bounds`, `Poincare4D.A9Y.negativeMiddle_collar_eq` | `source/A9YNegativeMiddleRead.lean` | `build/A9YNegativeMiddleRead-001.json` | Negative middle attaching point `ℓ₀ = 3π/4` off `joinSupport` and uniform quadratic bounds `-(3/2) D² ≤ ℓ - smoothGraph D ℓ ≤ -(1/10) D²` |
| `Poincare4D.A9Y.negativeMiddle_attaching_read` | `source/A9YNegativeSeamReadR2.lean` | `build/A9YNegativeSeamReadR2-001.json` | Two-sided crossing-chart read of `actualExtendedCore` around `negativeMiddleAttachingSource` |
| `Poincare4D.A9Y.negativePort_attaching_obstruction` | `source/A9YNegativeObstructionR2.lean` | `build/A9YNegativeObstructionR2-001.json` | General refutation: `SeamRead S` + negative port with `negativeMiddleAttachingSource a ∉ B a` ⇒ `IsEmpty (Row3GeometryR32 Q S B)` |
| `Poincare4D.A9Y.negativePinnedR2_geometry_empty` | `source/A9YNegativeObstructionR2.lean` | `build/A9YNegativeObstructionR2-001.json` | **T3 REFUTATION**: `IsEmpty (Row3GeometryR32 negativeUnaryTower negativePinnedR2.smoothStage joinSupport)` |
| `Poincare4D.A9Y.negativePinnedR2_not_joinedCoreAttachingRegular` | `source/A9YNegativeObstructionR2.lean` | `build/A9YNegativeObstructionR2-001.json` | `¬ JoinedCoreAttachingRegular negativePinnedR2.smoothStage negativeUnaryPort` |
| `Poincare4D.A9Y.c2_halfplane_ray_obstruction` | `source/A9YHalfPlaneTaylor.lean` | `build/A9YHalfPlaneTaylor-001.json` | Pure `C²` half-plane single-sequence ray obstruction |
| `Poincare4D.A9Y.positiveJunction_outside_solve` | `source/A9YPositiveJunctionRead.lean` | `build/A9YPositiveJunctionRead-001.json` | IVT exact inversion of `parentCoord` for cont5 `ordinaryJoinRaw` along `s = 0` (`q.2.re ≥ 40 P²`) |
| `Poincare4D.A9Y.positiveJunction_seam_data` | `source/A9YPositiveJunctionSeamR2.lean` | `build/A9YPositiveJunctionSeamR2-001.json` | Two-sided crossing-chart data for `joinedCore unaryPort` at `τ = 1/2, ‖z‖ = r` |
| `Poincare4D.A9Y.positiveJoinedCore_no_recharted_immersion` | `source/A9YPositiveJoinedCoreObstructionR2.lean` | `build/A9YPositiveJoinedCoreObstructionR2-001.json` | General refutation: cont5's `joinedCore unaryPort` has `I.source.regular ≠ univ` in ANY stage with `SeamRead S` and ANY compatible atlas `C` |
| `Poincare4D.A9Y.positivePinnedR2_joinedCore_immersion_empty` | `source/A9YPositiveJoinedCoreObstructionR2.lean` | `build/A9YPositiveJoinedCoreObstructionR2-001.json` | **T4 cont6-path REFUTATION**: `IsEmpty {I : JoinedCoreImmersions positivePinnedAtlasR2 // ∀ a, (I a).source.regular = univ}` |
| `Poincare4D.A9Y.positiveCollar_flat_eq`, `Poincare4D.A9Y.positiveCenterAttaching_flat_read` | `source/A9YPositiveOffSupportFlatR2.lean` | `build/A9YPositiveOffSupportFlatR2-001.json` | Positive attaching-circle flat-plane read `{q.2 = 0}` on both sides of `‖z‖ = r` at `τ = 1/4` (off `joinSupport`) |
| `Poincare4D.A9Y.seamToSwappedGauge_eq_positiveSourceGauge`, `Poincare4D.A9Y.seamToSwappedGauge_smoothAt`, `Poincare4D.A9Y.seamToSwappedGauge_det_pos` | `source/A9YPositiveGaugeTransition.lean` | `build/A9YPositiveGaugeTransition-001.json` | `C^∞` positive-determinant (`det ≥ 1/4 > 0`) transition from crossing-chart coordinates to swapped `positiveSourceGauge` on `{y < 0}` |
| `Poincare4D.A9Y.Audit` | `source/A9YAudit.lean` | `build/A9YAudit-001.json` | Combined import, exact frozen signature checks, and `#print axioms` audit |

## 2. Non-vacuity labels and producers

- `A9Y.SeamRead`: **NON-VACUOUS** (READY FOR ADOPTION, Rule 3.5). Producer: `A9Y.smoothStageWithSeamRead` (every `T : LevelTree`, every `m : ℕ`, both signs, every port index); instantiated on actual pins by `positivePinnedR2_seamRead` and `negativePinnedR2_seamRead`; cont4–cont6 consumer theorems re-proved on the R2 pins in `A9YPinsR2.lean`.
- `A9Y.negativePort_attaching_obstruction`, `A9Y.negativeMiddle_attaching_read`: **NON-VACUOUS**. Producer on actual negative pin: `negativePinnedR2_seamRead` + `negativeMiddleAttachingSource_off_joinSupport`, instantiated unconditionally as `A9Y.negativePinnedR2_geometry_empty` and `A9Y.negativePinnedR2_not_joinedCoreAttachingRegular`.
- `A9Y.positiveJoinedCore_no_recharted_immersion`, `A9Y.positiveJunction_seam_data`: **NON-VACUOUS**. Producer on actual positive pin: `positivePinnedR2_seamRead` + `positivePinnedAtlasR2_compatible`, instantiated unconditionally as `A9Y.positivePinnedR2_joinedCore_immersion_empty`.
- `A9Y.positiveCenterAttaching_flat_read`: **NON-VACUOUS**. Producer on actual positive pin: `positivePinnedR2_seamRead` (`w = (unaryTower.children 1).symm unaryPort`).
- `A9Y.seamToSwappedGauge_smoothAt`, `A9Y.seamToSwappedGauge_det_pos`: **NON-VACUOUS**. Producer: `(τ', -positiveCollarDepth u ℓ)` with `positiveCollarDepth_pos` (`u < 1`).
- `A9Y.negativePinnedGeometryR2OfResidues` & `A9Y.positivePinnedGeometryR2OfRechartedCore` (`A9YPinsR2.lean`): **CONDITIONAL / VACUOUS HYPOTHESIS** (explicitly superseded by the compiled refutations in §4).

## 3. REDUCED results and exact remaining hypotheses

1. **Positive pin frozen inhabitant `Row3GeometryR32 unaryTower positivePinnedR2.smoothStage joinSupport`** — **REDUCED / OPEN** (1 open leaf).
   - Off `joinSupport`, `actualExtendedCore` is flat `{q.2 = 0}` at `τ = 1/4, ‖z‖ = r` (`A9YPositiveOffSupportFlatR2`) and glues smoothly with positive Jacobian determinant to `positiveSourceGauge` (`A9YPositiveGaugeTransition`).
   - Because cont5's `joinedCore unaryPort` is obstructed at `τ = 1/2, ‖z‖ = r` (`positivePinnedR2_joinedCore_immersion_empty`), inhabiting `Row3GeometryR32 unaryTower positivePinnedR2.smoothStage joinSupport` requires:
     (a) a revised proper positive core track `posTrackR2 : C(unitInterval × Plane, Complement unaryTower)` fixed outside `joinSupport unaryPort`, equal to `actualExtendedCore` at `t = 0`, off `physicalBoundary`, with unique torus contact at `rightArmContactParam`, whose time-1 map `posCoreR2` follows the flat crossing-chart slice `Γ(τ - D * I, 0)` in a collar `0 < D < ε₀` (`ε₀ / 2 < joinBandWidth false = 1/320`) inside `interior (joinSupport unaryPort)` around `τ = 0, 1/2` and blends smoothly into `ordinaryJoinRaw` away from `‖z‖ = r`;
     (b) a globally regular recharted oriented source atlas `posSourceR2 : OrientedCharts Plane Plane` (`regular = univ`, `CoreSourceStandardAt` at the two child centres and at `rightArmContactParam`) combining standard coordinates (`‖z‖ < r`, outside arc, torus contact), crossing-chart coordinates `(τ', y)` around `‖z‖ = r`, and swapped `positiveGaugeChart` coordinates `(r₂, r₁)` on the local arc (`‖z‖ > r`);
     (c) exterior injectivity (`NoExteriorDoublePoints`) for `posCoreR2`.
2. `A9Y.negativePinnedGeometryR2OfResidues` and `A9Y.positivePinnedGeometryR2OfRechartedCore` (`A9YPinsR2.lean`): exact R2 ports of cont6's reductions, now proved to have empty hypothesis types (§4).

## 4. REFUTED statements

1. **`Row3GeometryR32 negativeUnaryTower negativePinnedR2.smoothStage joinSupport`** — **REFUTED** by `Poincare4D.A9Y.negativePinnedR2_geometry_empty` (`A9YNegativeObstructionR2-001.json`; general form `negativePort_attaching_obstruction`). Offending clause: `core_track_fixed` against `joinSupport` leaves `negativeMiddleAttachingSource` (`ℓ₀ = 3π/4`) fixed while `collarReal true` in `SmoothStage` has a non-vanishing quadratic curvature jump `ℓ - smoothGraph D ℓ = Θ(-D²)` across `‖z‖ = r`.
2. **`JoinedCoreAttachingRegular negativePinnedR2.smoothStage negativeUnaryPort`** — **REFUTED** by `Poincare4D.A9Y.negativePinnedR2_not_joinedCoreAttachingRegular` (`A9YNegativeObstructionR2-001.json`).
3. **`{I : JoinedCoreImmersions positivePinnedAtlasR2 // ∀ a, (I a).source.regular = univ}`** (hypothesis of `positivePinnedGeometryR2OfRechartedCore` / cont6 T4 route) — **REFUTED** by `Poincare4D.A9Y.positivePinnedR2_joinedCore_immersion_empty` (`A9YPositiveJoinedCoreObstructionR2-001.json`; general form `positiveJoinedCore_no_recharted_immersion`). Offending clause: cont5's `joinedCore unaryPort` deviates quadratically (`q.2.re ≥ 40 P² = Θ(δ²)`) off the flat slice along `s = 0` at `τ = 1/2, ‖z‖ = r`.
4. **`{E : Row3GeometryR32 unaryTower positivePinnedR2.smoothStage joinSupport // (E.core_immersion unaryPort).source = standardCharts Plane}`** — **REFUTED** by `Poincare4D.A9Y.positivePinnedR2_standardSource_geometry_empty` (`A9YPinsR2-001.json`).

## 5. NOT BUILT material

- Zero unbuilt or failed files in `source/` (all 15 modules in `source/` have exit-0 receipts matching current source hashes).
- Scratch probes in `dev/probe/` (`CheckSeamMath.lean`, `ProbeSeamSupplier.lean`, `ProbePinsCheck.lean`, `PrintCollar.lean`, plus `dev/probe/runs/`): non-evidence scratch only.

## 6. Next steps and lead decisions required

1. **Lead decision — adopt R2 supplier (`READY FOR ADOPTION`)**: Adopt `A9Y.SeamRead`, `A9Y.smoothStageWithSeamRead`, and `A9YPinsR2` (`positivePinnedR2`, `negativePinnedR2`) as the canonical smooth-stage pins replacing the opaque `.some` pins.
2. **Lead decision — negative pin revision (REQUIRED to unblock negative inhabitant)**: Because `Row3GeometryR32 negativeUnaryTower negativePinnedR2.smoothStage joinSupport` is provably empty, the lead must choose between:
   - **Option N1 (recommended, cheapest)**: Revise the frozen negative bend support `joinSupport` → `joinSupportR2` to include the entire negative local attaching collar `{z : r/2 ≤ ‖z‖ ≤ r_max, τ ∈ [0, 1/2]}` (or a strip around `‖z‖ = r` across the negative middle arc `ℓ ∈ [π/2, 3π/2]`), allowing a negative core track to match `collarReal true ((τ, 0), D)` near `‖z‖ = r` and blend to `actualExtendedCore` at strictly positive depth `D ≥ ε₀`. Keeps `SmoothStage` completely frozen.
   - **Option N2**: Revise `collarBase true` in the smooth-stage supplier so `actualExtendedCore` lies on `{q.2 = 0}` along the negative middle arc (heavier, touches upstream smooth-stage atlas).
3. **Next run — positive pin inhabitant (no frozen-record revision needed)**: Keep the frozen `Row3GeometryR32 unaryTower positivePinnedR2.smoothStage joinSupport` intact, replace cont5's `joinedCore` with a new positive track `posTrackR2` (following `Γ(τ - D*I, 0)` near `‖z‖ = r` inside `interior (joinSupport unaryPort)` and blending to `ordinaryJoinRaw` away from `‖z‖ = r`), assemble the oriented 3-chart source atlas using `A9YPositiveOffSupportFlatR2` + `A9YPositiveGaugeTransition` + `positiveGaugeChart`, prove exterior injectivity, and construct the closed term `positivePinnedGeometryR2`.
