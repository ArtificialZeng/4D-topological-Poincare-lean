# LEAD-R17-A9 — Truth Audit (`TRUTH.md`, Rule 3.1)

All verdicts below are backed by compiled theorems in `source/` with official exit-0 receipts in `build/` and verified axiom closures `[propext, Classical.choice, Quot.sound]` in `A9YAudit.lean` (`A9YAudit-001.json`).

## 1. Negative R2 pin — `Row3GeometryR32 negativeUnaryTower negativePinnedR2.smoothStage joinSupport`

- **Verdict**: **FALSE (REFUTED)**
- **Refuting theorems**:
  - `Poincare4D.A9Y.negativePinnedR2_geometry_empty : IsEmpty (Row3GeometryR32 negativeUnaryTower negativePinnedR2.smoothStage joinSupport)` (`source/A9YNegativeObstructionR2.lean`, `build/A9YNegativeObstructionR2-001.json`)
  - `Poincare4D.A9Y.negativePort_attaching_obstruction` (general: for ANY `Q`, `S` with `SeamRead S`, `B`, and negative port `a` with `negativeMiddleAttachingSource a ∉ B a`, `IsEmpty (Row3GeometryR32 Q S B)`)
  - `Poincare4D.A9Y.negativePinnedR2_not_joinedCoreAttachingRegular : ¬ JoinedCoreAttachingRegular negativePinnedR2.smoothStage negativeUnaryPort`
- **Mechanism**:
  - At `ℓ₀ = 3π/4` (`τ₀ ∈ (1/16, 1/4)`), the attaching-circle point `z₀ = negativeMiddleAttachingSource a` lies strictly outside `joinSupport a` (`negativeMiddleAttachingSource_off_joinSupport`).
  - Therefore every `E : Row3GeometryR32 Q S joinSupport` satisfies `E.core a = actualExtendedCore Q a` on a neighbourhood of `z₀`.
  - In the crossing chart `φ` supplied by `SeamRead S`, the child side (`‖z‖ ≤ r`, `q.1.im ≥ 0`) maps into `{q.2 = 0}`, while the parent side (`‖z‖ > r`, `q.1.im = -D < 0` with `D = 2(1 - r/‖z‖) normalRadius`) maps via `collarReal true` to `q.2.im = 0` and `q.2.re = ℓ - smoothGraph D ℓ`, satisfying `-(3/2) D^2 ≤ q.2.re ≤ -(1/10) D^2` uniformly on `ℓ ∈ [2π/3, 5π/6]`, `0 < D ≤ π/6` (`smoothGraph_middle_diff_bounds`, `negativeMiddle_collar_eq`, `negativeMiddle_attaching_read`).
  - By `c2_halfplane_quadratic_obstruction` (`A9YCurvatureObstruction-002.json`), no `C²` (hence no `C^∞`) immersion in any source coordinates can realize this curvature jump across `{q.1.im = 0}`.
- **Offending clause**: The frozen pair `(SmoothStage, joinSupport)` leaves `negativeMiddleAttachingSource a` outside `joinSupport a` while `collarBase true` bends `smoothGraph D ℓ` away from `ℓ` quadratically in `D`.

## 2. Positive R2 pin — cont5/cont6 fixed-core reduction (`JoinedCoreImmersions` / `positivePinnedGeometryR2OfRechartedCore`)

- **Verdict**: **FALSE (REFUTED)**
- **Refuting theorems**:
  - `Poincare4D.A9Y.positivePinnedR2_joinedCore_immersion_empty : IsEmpty {I : JoinedCoreImmersions positivePinnedAtlasR2 // ∀ a, (I a).source.regular = univ}` (`source/A9YPositiveJoinedCoreObstructionR2.lean`, `build/A9YPositiveJoinedCoreObstructionR2-001.json`)
  - `Poincare4D.A9Y.positiveJoinedCore_no_recharted_immersion` (general: for ANY `S : SmoothStage unaryTower 2` with `SeamRead S`, ANY `C` with `RootChartsCompatible S C`, and ANY `I : ImmersedSurface ... (joinedCore unaryPort)`, `I.source.regular ≠ univ`)
  - `Poincare4D.A9Y.positivePinnedR2_standardSource_geometry_empty` (port of cont6's standard-source obstruction to `positivePinnedR2`, `build/A9YPinsR2-001.json`)
- **Mechanism**:
  - At `z₀ = positiveJunctionAttachingSource = (ordinaryJoinMark unaryPort true 0).val` (`‖z₀‖ = r`, `τ = 1/2`), `joinedCore unaryPort` agrees with `actualExtendedCore` on `‖z‖ ≤ r`, so in the crossing chart `φ` at `τ = 1/2` it maps the open half-plane `{0 < q.1.im < r/2}` into `{q.2 = 0}` (`positiveJunction_seam_data`, `A9YPositiveJunctionSeamR2-001.json`).
  - Along the parent ray `s = 0, u = 1 - δ` (`δ → 0⁺`), `joinedCore unaryPort` uses `P = joinHinge (u(1-u)/320) 0 = Θ(δ)` (`joinHingeUnit_zero_pos`), pushing the image off the outside curve `gamma(t, 0)` into `parentCoord` with `q.1.re = 1/2 + Θ(δ)`, `q.1.im = -(1/8) δ`, and `q.2.re ≥ 40 P^2 = Θ(δ^2) ≥ c ‖q.1 - q₀.1‖^2` (`positiveJunction_outside_solve`, `A9YPositiveJunctionRead-001.json`).
  - By `c2_halfplane_ray_obstruction` (`A9YHalfPlaneTaylor-001.json`), vanishing of `N.2` on the open half-plane forces `fderiv` and second `fderiv` of `N.2` to vanish at `p₀` and `N.1` to be locally bi-Lipschitz, contradicting `q.2.re ≥ c ‖q.1 - q₀.1‖^2` along the approaching sequence for EVERY recharted source atlas.
- **Offending clause**: Not the frozen record `Row3GeometryR32`, but cont5's fixed core map `joinedCore unaryPort`, whose `joinTaperWidth` does not match the smooth stage's `jPolar`/`parentCoord` seam chart at `τ = 1/2, ‖z‖ = r`.

## 3. Positive R2 pin — `Row3GeometryR32 unaryTower positivePinnedR2.smoothStage joinSupport` itself

- **Verdict**: **SURVIVES** (off `joinSupport`; no obstruction found)
- **Supporting compiled theorems**:
  - `Poincare4D.A9Y.positiveCollar_flat_eq` & `Poincare4D.A9Y.positiveCenterAttaching_flat_read` (`source/A9YPositiveOffSupportFlatR2.lean`, `build/A9YPositiveOffSupportFlatR2-001.json`): at `z₀ = r • eArg (1/4)` (`ℓ = 0`, strictly off `joinSupport`), `actualExtendedCore` lies identically in the flat 2-plane `{q.2 = 0}` of the crossing chart `φ` on BOTH sides of `‖z‖ = r`.
  - `Poincare4D.A9Y.seamToSwappedGauge_eq_positiveSourceGauge`, `Poincare4D.A9Y.seamToSwappedGauge_smoothAt`, `Poincare4D.A9Y.seamToSwappedGauge_det_pos` (`source/A9YPositiveGaugeTransition.lean`, `build/A9YPositiveGaugeTransition-001.json`): on the parent half-plane `{y < 0}`, the transition from crossing-chart seam coordinates `(τ', y)` to swapped `positiveSourceGauge` coordinates `(r₂, r₁)` is `C^∞` across `ℓ' = 0` with strictly positive Jacobian determinant `4 * gap * (1 - d / (2 √(ℓ'² + d²))) ≥ 1/4 > 0`.
  - Both junction corners `τ = 0, 1/2` at `‖z‖ = r` lie inside `interior (joinSupport unaryPort)` (`A9X.ordinaryJoin_interior_joinSupport`), so a revised positive core track inside `joinSupport` following `Γ(τ - D*I, 0)` near `‖z‖ = r` can avoid the `joinedCore` obstruction while remaining fixed outside `joinSupport`.
