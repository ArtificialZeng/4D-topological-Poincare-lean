import Poincare4DModern.Outer.BKKPR20_Step3_FAB3_LGCancelEmpty
import Poincare4DModern.Outer.BKKPR20_Step3_SmoothDoubleTubeFamily5D

/-! **Lane FAB3, part 3: the generic "empty sum" lemma for the `L_g_cancel` clause.**

`SmoothDoubleTubedCliffordNeckFamily` (`Outer/BKKPR20_Step3_SmoothDoubleTubeFamily5D.lean:27`)
states the `L_g_cancel` clause as

```
L_g_cancel : ∀ k₁ k₂ : χ,
  let gP := (G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)
  let gN := ((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D
  letI : Fintype {q : SphereS2 × SphereS2 | (L k₁).core q.1 = gP.core q.2} := (L_gPos_fin k₁ k₂).fintype
  letI : Fintype {q : SphereS2 × SphereS2 | (L k₁).core q.1 = gN.core q.2} := (L_gNeg_fin k₁ k₂).fintype
  (∑ q : {q : SphereS2 × SphereS2 | (L k₁).core q.1 = gP.core q.2},
    manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L k₁) q.1.1)
      (annularSphereLocalCoreMap4D gP q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
  (∑ q : {q : SphereS2 × SphereS2 | (L k₁).core q.1 = gN.core q.2},
    manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L k₁) q.1.1)
      (annularSphereLocalCoreMap4D gN q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0
```

This file proves the *generic* algebraic fact that turns the emptiness established in
`BKKPR20_Step3_FAB3_LGCancelEmpty.lean` into the `= 0` conclusion: **a sum over an empty
index type is `0`.** The statement is deliberately independent of the collar system and of the
partner, so that whoever writes the family producer can use it verbatim.

The point of separating this from part 2 is that the family clause is stated with `letI`
`Fintype` instances installed from a finiteness hypothesis (`L_gPos_fin`, `L_gNeg_fin`); the
emptiness of the *set* is what forces those instances to be empty, and hence the sums to
vanish. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold BigOperators

/-! ## Section 1: a sum over an empty index type vanishes -/

section EmptySum

variable {ι : Type} [Fintype ι] {β : Type} [AddCommMonoid β] (f : ι → β)

/-- **A sum over an empty `Fintype` index type is `0`.** -/
theorem step3_sum_eq_zero_of_isEmpty_FAB3 (h : IsEmpty ι) :
    (∑ i : ι, f i) = 0 := by
  letI : IsEmpty ι := h
  rw [Finset.univ_eq_empty, Finset.sum_empty]

/-- **A sum whose summands all vanish is `0`.** -/
theorem step3_sum_eq_zero_of_all_zero_FAB3 (h : ∀ i : ι, f i = 0) :
    (∑ i : ι, f i) = 0 := by
  exact Finset.sum_eq_zero (fun i _ => h i)

end EmptySum

/-! ## Section 2: the `L_g_cancel` clause is `0` when the two intersection sets are empty -/

section LGCancelEmpty

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {χ : Type}
  (orient : SmoothOrientation4D M)
  (L : χ → AnnularCInfFramedSphere M ∅)
  (G : χ → AnnularCInfFramedSphere M ∅)
  (v₁ v₂ : χ → Euc 2) (r₀ : χ → ℝ) (hr₀ : ∀ k, 0 < r₀ k)
  (hb₁ : ∀ k, ‖v₁ k‖ + r₀ k ≤ 1) (hb₂ : ∀ k, ‖v₂ k‖ + r₀ k ≤ 1)

/-- **The `L_g_cancel` clause of `SmoothDoubleTubedCliffordNeckFamily` holds whenever both
intersection sets are empty.** The two `Fintype` instances are installed exactly as the family
clause installs them, from the finiteness hypotheses `hfinP` and `hfinN`; the emptiness of the
underlying sets then forces both sums to be `0`.

This is the reusable algebraic core of the clause: it is stated for arbitrary `gP gN`, so it
also covers the `dual_g_cancel` clause, whose index sets are `{q | (N k₁).core q.1 = gP.core q.2}`. -/
theorem step3_L_g_cancel_of_empty_FAB3
    (hfinP : ∀ k₁ k₂ : χ,
      {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2}.Finite)
    (hfinN : ∀ k₁ k₂ : χ,
      {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2}.Finite)
    (hEmptyP : ∀ k₁ k₂ : χ,
      {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} = ∅)
    (hEmptyN : ∀ k₁ k₂ : χ,
      {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
        (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} = ∅)
    (k₁ k₂ : χ) :
    (let gP := (G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)
     let gN := ((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D
     letI : Fintype {q : SphereS2 × SphereS2 | (L k₁).core q.1 = gP.core q.2} :=
       (hfinP k₁ k₂).fintype
     letI : Fintype {q : SphereS2 × SphereS2 | (L k₁).core q.1 = gN.core q.2} :=
       (hfinN k₁ k₂).fintype
     (∑ q : {q : SphereS2 × SphereS2 | (L k₁).core q.1 = gP.core q.2},
       manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L k₁) q.1.1)
         (annularSphereLocalCoreMap4D gP q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
     (∑ q : {q : SphereS2 × SphereS2 | (L k₁).core q.1 = gN.core q.2},
       manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L k₁) q.1.1)
         (annularSphereLocalCoreMap4D gN q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0) := by
  have hEP : IsEmpty {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} := by
    constructor
    intro x
    have hx : x.1 ∈ (∅ : Set (SphereS2 × SphereS2)) := hEmptyP k₁ k₂ ▸ x.property
    exact (Set.mem_empty_iff_false x.1).mp hx
  have hEN : IsEmpty {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} := by
    constructor
    intro x
    have hx : x.1 ∈ (∅ : Set (SphereS2 × SphereS2)) := hEmptyN k₁ k₂ ▸ x.property
    exact (Set.mem_empty_iff_false x.1).mp hx
  letI : Fintype {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} := (hfinP k₁ k₂).fintype
  letI : Fintype {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} := (hfinN k₁ k₂).fintype
  letI : IsEmpty {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} := hEP
  letI : IsEmpty {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2} := hEN
  show (∑ q : {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L k₁) q.1.1)
        (annularSphereLocalCoreMap4D ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)) q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
    (∑ q : {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L k₁) q.1.1)
        (annularSphereLocalCoreMap4D (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D) q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0
  rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.univ_eq_empty, Finset.sum_empty]
  exact zero_add 0

end LGCancelEmpty

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.step3_sum_eq_zero_of_isEmpty_FAB3
#print axioms Poincare4DModern.Outer.step3_sum_eq_zero_of_all_zero_FAB3
#print axioms Poincare4DModern.Outer.step3_L_g_cancel_of_empty_FAB3
