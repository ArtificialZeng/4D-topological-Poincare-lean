import Poincare4DModern.Outer.BKKPR20_Step3_FAB3_EmptySumAlgebra

/-! **Lane FAB3, part 4: the emptiness of the `L`-vs-partner intersection sets makes SIX MORE
clauses of `SmoothDoubleTubedCliffordNeckFamily` vacuous.**

`SmoothDoubleTubedCliffordNeckFamily` (`Outer/BKKPR20_Step3_SmoothDoubleTubeFamily5D.lean:27`)
states, besides the `L_g_cancel` clause (discharged by emptiness in
`BKKPR20_Step3_FAB3_EmptySumAlgebra.lean`), the four clauses

```
L_gPos_zone : ∀ k₁ k₂ (w₁ w₂ : SphereS2),
  (L k₁).core w₁ = gP.core w₂ → |w₁.1 2| < 3 / 4 ∧ -1 / 4 < w₂.1 2
L_gNeg_zone : ∀ k₁ k₂ (w₁ w₂ : SphereS2),
  (L k₁).core w₁ = gN.core w₂ → |w₁.1 2| < 3 / 4 ∧ w₂.1 2 < 1 / 4
L_gPos_fin  : ∀ k₁ k₂, {q : SphereS2 × SphereS2 | (L k₁).core q.1 = gP.core q.2}.Finite
L_gNeg_fin  : ∀ k₁ k₂, {q : SphereS2 × SphereS2 | (L k₁).core q.1 = gN.core q.2}.Finite
L_gPos_tr   : ∀ k₁ k₂ (q : SphereS2 × SphereS2),
  (L k₁).core q.1 = gP.core q.2 → manifoldTransverseSign4D … ≠ 0
L_gNeg_tr   : ∀ k₁ k₂ (q : SphereS2 × SphereS2),
  (L k₁).core q.1 = gN.core q.2 → manifoldTransverseSign4D … ≠ 0
```

**All six are implications from an equality inside the (empty) intersection set**, and all six
are therefore vacuous as soon as that set is empty — which part 2 of the lane proved for the
aligned partner `G`.

This file compiles that consequence: it is a *generic* implication, stated for an arbitrary
pair of framed spheres, so it applies verbatim to whatever partner the family producer uses.

Note the contrast with the DISC clauses (`disc_gPos_north`, `disc_gPos_tr`, `disc_g_cancel`):
those concern the Whitney DISC core `C.φ k (whitneyInnerCoreEuc4 u)`, which lies in the collar's
inner HOLE and is therefore NOT contained in the thick-collar image; the partner may genuinely
meet it. `disc_g_cancel` is therefore NOT discharged by emptiness. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold BigOperators

/-! ## Section 1: generic vacuity of the `L`-vs-partner zone / finiteness / transversality
clauses -/

section LGVacuous

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {χ : Type}
  (orient : SmoothOrientation4D M)
  (L : χ → AnnularCInfFramedSphere M ∅)
  (G : χ → AnnularCInfFramedSphere M ∅)
  (v₁ v₂ : χ → Euc 2) (r₀ : χ → ℝ) (hr₀ : ∀ k, 0 < r₀ k)
  (hb₁ : ∀ k, ‖v₁ k‖ + r₀ k ≤ 1) (hb₂ : ∀ k, ‖v₂ k‖ + r₀ k ≤ 1)

/-- **The `L_gPos_zone` clause is vacuous when the intersection set is empty.** -/
theorem step3_L_gPos_zone_of_empty_FAB3
    (hEmptyP : ∀ k₁ k₂ : χ,
      {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} = ∅) :
    ∀ (k₁ k₂ : χ) (w₁ w₂ : SphereS2),
      (L k₁).core w₁ = ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core w₂ →
        |w₁.1 2| < 3 / 4 ∧ -1 / 4 < w₂.1 2 := by
  intro k₁ k₂ w₁ w₂ hEq
  have hmem : (w₁, w₂) ∈
      {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} := Set.mem_setOf_eq.mpr hEq
  have hempty : (w₁, w₂) ∈ (∅ : Set (SphereS2 × SphereS2)) := hEmptyP k₁ k₂ ▸ hmem
  exact False.elim ((Set.mem_empty_iff_false _).mp hempty)

/-- **The `L_gNeg_zone` clause is vacuous when the intersection set is empty.** -/
theorem step3_L_gNeg_zone_of_empty_FAB3
    (hEmptyN : ∀ k₁ k₂ : χ,
      {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} = ∅) :
    ∀ (k₁ k₂ : χ) (w₁ w₂ : SphereS2),
      (L k₁).core w₁ =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core w₂ →
        |w₁.1 2| < 3 / 4 ∧ w₂.1 2 < 1 / 4 := by
  intro k₁ k₂ w₁ w₂ hEq
  have hmem : (w₁, w₂) ∈
      {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} :=
    Set.mem_setOf_eq.mpr hEq
  have hempty : (w₁, w₂) ∈ (∅ : Set (SphereS2 × SphereS2)) := hEmptyN k₁ k₂ ▸ hmem
  exact False.elim ((Set.mem_empty_iff_false _).mp hempty)

/-- **The `L_gPos_fin` clause holds when the intersection set is empty** (an empty set is
finite). -/
theorem step3_L_gPos_fin_of_empty_FAB3
    (hEmptyP : ∀ k₁ k₂ : χ,
      {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} = ∅) :
    ∀ (k₁ k₂ : χ),
      {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2}.Finite := by
  intro k₁ k₂
  rw [hEmptyP k₁ k₂]
  exact Set.finite_empty

/-- **The `L_gNeg_fin` clause holds when the intersection set is empty.** -/
theorem step3_L_gNeg_fin_of_empty_FAB3
    (hEmptyN : ∀ k₁ k₂ : χ,
      {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} = ∅) :
    ∀ (k₁ k₂ : χ),
      {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2}.Finite := by
  intro k₁ k₂
  rw [hEmptyN k₁ k₂]
  exact Set.finite_empty

/-- **The `L_gPos_tr` clause is vacuous when the intersection set is empty.** -/
theorem step3_L_gPos_tr_of_empty_FAB3
    (hEmptyP : ∀ k₁ k₂ : χ,
      {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} = ∅) :
    ∀ (k₁ k₂ : χ) (q : SphereS2 × SphereS2),
      (L k₁).core q.1 = ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2 →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L k₁) q.1)
          (annularSphereLocalCoreMap4D
            ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)) q.2)
          (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
  intro k₁ k₂ q hEq
  have hmem : q ∈ {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} := Set.mem_setOf_eq.mpr hEq
  have hempty : q ∈ (∅ : Set (SphereS2 × SphereS2)) := hEmptyP k₁ k₂ ▸ hmem
  exact False.elim ((Set.mem_empty_iff_false _).mp hempty)

/-- **The `L_gNeg_tr` clause is vacuous when the intersection set is empty.** -/
theorem step3_L_gNeg_tr_of_empty_FAB3
    (hEmptyN : ∀ k₁ k₂ : χ,
      {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} = ∅) :
    ∀ (k₁ k₂ : χ) (q : SphereS2 × SphereS2),
      (L k₁).core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2 →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L k₁) q.1)
          (annularSphereLocalCoreMap4D
            (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D) q.2)
          (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
  intro k₁ k₂ q hEq
  have hmem : q ∈ {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} :=
    Set.mem_setOf_eq.mpr hEq
  have hempty : q ∈ (∅ : Set (SphereS2 × SphereS2)) := hEmptyN k₁ k₂ ▸ hmem
  exact False.elim ((Set.mem_empty_iff_false _).mp hempty)

end LGVacuous

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.step3_L_gPos_zone_of_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_L_gNeg_zone_of_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_L_gPos_fin_of_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_L_gNeg_fin_of_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_L_gPos_tr_of_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_L_gNeg_tr_of_empty_FAB3
