import Poincare4DModern.Outer.BKKPR20_Step3_FAB3_DualCrossIndex
import Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckExtendedBand5D

/-! **Lane FAB3, part 9: the five `hNeck*` clauses of `SmoothDoubleTubedCliffordNeckFamily`.**

`SmoothDoubleTubedCliffordNeckFamily` (`Outer/BKKPR20_Step3_SmoothDoubleTubeFamily5D.lean:27`)
states, at the end of the structure,

```
hNeck₁_inj       : ∀ k, InjOn (fun w => (N k).toAnnularCInfFramedSphere.core w) {w | |w.1 2 - 1/2| ≤ 1/8}
hNeck₂_inj       : ∀ k, InjOn (fun w => (N k).toAnnularCInfFramedSphere.core w) {w | |w.1 2 + 1/2| ≤ 1/8}
hNecks_disj      : ∀ k, ∀ w₁ w₂, |w₁.1 2 - 1/2| ≤ 1/8 → |w₂.1 2 + 1/2| ≤ 1/8 → (N k).core w₁ ≠ (N k).core w₂
hNeck₁_avoid_rest: ∀ k, ∀ w₁ w₂, |w₁.1 2 - 1/2| ≤ 1/8 →
                     (|w₂.1 2| < 3/8 ∨ 5/8 < w₂.1 2 ∨ w₂.1 2 < -5/8) → (N k).core w₁ ≠ (N k).core w₂
hNeck₂_avoid_rest: ∀ k, ∀ w₁ w₂, |w₂.1 2 + 1/2| ≤ 1/8 → (same) → (N k).core w₁ ≠ (N k).core w₂
```

## Where the proofs come from

* **Injectivity.** `Outer/BKKPR20_Step3_SmoothNeckExtendedBand5D.lean` already compiles
  `SmoothDoubleTubeNeckData.inj_core_neck1_extended` (injectivity of the neck core on the
  *wider* band `|w.1 2 - 1/2| < 9/64`) and `inj_core_neck2_extended` (south, `< 9/64`), both
  conditional on the guide-cylinder injectivity
  `Set.InjOn N.ψ₁ (smoothNeckGuideCylinder N.ε₁)` resp. `… ψ₂ …`. Since
  `1/8 = 8/64 < 9/64`, the family's band `≤ 1/8` is a **subset** of the compiled band, so
  `hNeck₁_inj` and `hNeck₂_inj` follow by `Set.InjOn.mono`.

* **The "avoid the rest" clauses.** The three alternatives in the hypothesis
  `|w₂.1 2| < 3/8 ∨ 5/8 < w₂.1 2 ∨ w₂.1 2 < -5/8` are the *belt*, *north cap* and *south cap*
  zones of the neck core. By lane file #8's exact three-zone identification
  (`step3_neckCore_eq_L_core_FAB3`, `step3_neckCore_eq_gPos_core_FAB3`,
  `step3_neckCore_eq_gNeg_core_FAB3`) those points lie on `L`'s core resp. on the partner's two
  push-off cores. So the clause is discharged by the three disjointness hypotheses
  "`L`'s core misses the north band", "the partner's positive push-off core misses the north
  band", "the partner's negative push-off core misses the north band" (and symmetrically for the
  south band).

This file proves the reductions rigorously: it identifies the exact extra hypotheses each of the
five clauses needs, and proves the clauses when those hypotheses hold. It does **not** assert
the hypotheses for any particular neck. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold BigOperators

section NeckInjectivity

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {χ : Type}
  {L : χ → AnnularCInfFramedSphere M ∅}
  {G : χ → AnnularCInfFramedSphere M ∅}
  {v₁ v₂ : χ → Euc 2} {r₀ : χ → ℝ} {hr₀ : ∀ k, 0 < r₀ k}
  {hb₁ : ∀ k, ‖v₁ k‖ + r₀ k ≤ 1} {hb₂ : ∀ k, ‖v₂ k‖ + r₀ k ≤ 1}
  {N : ∀ k : χ, SmoothDoubleTubeNeckData (L k) (G k)
    (v₁ k) (v₂ k) (r₀ k) (hr₀ k) (hb₁ k) (hb₂ k)}

/-! ## Section 1: the two injectivity clauses -/

/-- **The family's north band `|w.1 2 - 1/2| ≤ 1/8` lies inside the compiled extended band
`|w.1 2 - 1/2| < 9/64`.** -/
lemma step3_northBand_subset_extended_FAB3 :
    {w : SphereS2 | |w.1 2 - 1/2| ≤ 1/8} ⊆ {w : SphereS2 | |w.1 2 - 1/2| < 9 / 64} := by
  intro w hw
  have h : |w.1 2 - 1/2| ≤ 1/8 := hw
  have h' := abs_le.mp h
  show |w.1 2 - 1/2| < 9 / 64
  rw [abs_lt]
  constructor
  · linarith
  · linarith

/-- **The family's south band `|w.1 2 + 1/2| ≤ 1/8` lies inside the compiled extended band
`|w.1 2 + 1/2| < 9/64`.** -/
lemma step3_southBand_subset_extended_FAB3 :
    {w : SphereS2 | |w.1 2 + 1/2| ≤ 1/8} ⊆ {w : SphereS2 | |w.1 2 + 1/2| < 9 / 64} := by
  intro w hw
  have h : |w.1 2 + 1/2| ≤ 1/8 := hw
  have h' := abs_le.mp h
  show |w.1 2 + 1/2| < 9 / 64
  rw [abs_lt]
  constructor
  · linarith
  · linarith

/-- **The `hNeck₁_inj` clause of `SmoothDoubleTubedCliffordNeckFamily`.**

It follows from the guide-cylinder injectivity `Set.InjOn N.ψ₁ (smoothNeckGuideCylinder N.ε₁)`
and the smallness `N.ε₁ ≤ 1/16` (which the compiled
`SmoothDoubleTubeNeckData.inj_core_neck1_extended` requires). -/
theorem step3_hNeck1_inj_FAB3
    (k : χ) (hε : (N k).ε₁ ≤ 1 / 16)
    (hguide : Set.InjOn (N k).ψ₁ (smoothNeckGuideCylinder (N k).ε₁)) :
    Set.InjOn (fun w : SphereS2 => (N k).toAnnularCInfFramedSphere.core w)
      {w : SphereS2 | |w.1 2 - 1 / 2| ≤ 1 / 8} :=
  Set.InjOn.mono (step3_northBand_subset_extended_FAB3)
    ((N k).inj_core_neck1_extended hε hguide)

/-- **The `hNeck₂_inj` clause of `SmoothDoubleTubedCliffordNeckFamily`.** -/
theorem step3_hNeck2_inj_FAB3
    (k : χ) (hε : (N k).ε₂ ≤ 1 / 16)
    (hguide : Set.InjOn (N k).ψ₂ (smoothNeckGuideCylinder (N k).ε₂)) :
    Set.InjOn (fun w : SphereS2 => (N k).toAnnularCInfFramedSphere.core w)
      {w : SphereS2 | |w.1 2 + 1 / 2| ≤ 1 / 8} :=
  Set.InjOn.mono (step3_southBand_subset_extended_FAB3)
    ((N k).inj_core_neck2_extended hε hguide)

/-! ## Section 2: the near-seam part of the two "avoid rest" clauses -/

/-- **The near-seam part of `hNeck₁_avoid_rest`.**

If `w₁` is in the north band `|w₁.1 2 - 1/2| ≤ 1/8` and `w₂` is in the extended band
`|w₂.1 2 - 1/2| < 9/64` but *outside* the north band, then the two neck core points differ. -/
theorem step3_hNeck1_avoid_nearSeam_FAB3
    (k : χ) (hε : (N k).ε₁ ≤ 1 / 16)
    (hguide : Set.InjOn (N k).ψ₁ (smoothNeckGuideCylinder (N k).ε₁))
    (w₁ w₂ : SphereS2) (hw₁ : |w₁.1 2 - 1 / 2| ≤ 1 / 8)
    (hw₂ : |w₂.1 2 - 1 / 2| < 9 / 64) (hw₂out : 1 / 8 < |w₂.1 2 - 1 / 2|) :
    (N k).toAnnularCInfFramedSphere.core w₁ ≠ (N k).toAnnularCInfFramedSphere.core w₂ :=
  (N k).neck1_avoid_retained_overlap hε hguide w₁ w₂ hw₁ hw₂ hw₂out

/-- **The near-seam part of `hNeck₂_avoid_rest`.** -/
theorem step3_hNeck2_avoid_nearSeam_FAB3
    (k : χ) (hε : (N k).ε₂ ≤ 1 / 16)
    (hguide : Set.InjOn (N k).ψ₂ (smoothNeckGuideCylinder (N k).ε₂))
    (w₁ w₂ : SphereS2) (hw₁ : |w₁.1 2 + 1 / 2| ≤ 1 / 8)
    (hw₂ : |w₂.1 2 + 1 / 2| < 9 / 64) (hw₂out : 1 / 8 < |w₂.1 2 + 1 / 2|) :
    (N k).toAnnularCInfFramedSphere.core w₁ ≠ (N k).toAnnularCInfFramedSphere.core w₂ :=
  (N k).neck2_avoid_retained_overlap hε hguide w₁ w₂ hw₁ hw₂ hw₂out

/-! ## Section 3: the two "avoid rest" clauses, from the zone identification -/

/-- **The `hNeck₁_avoid_rest` clause of `SmoothDoubleTubedCliffordNeckFamily`.**

This is the exact clause of the family. The three hypotheses say that `L`'s core, the partner's
positive push-off core and the partner's negative push-off core each miss the *north neck band*
(the image of the north band under the neck core map). Those are exactly the three zones the
clause's hypothesis ranges over: the belt (`|w₂.1 2| < 3/8`), the north cap (`5/8 < w₂.1 2`) and
the south cap (`w₂.1 2 < -5/8`). -/
theorem step3_hNeck1_avoid_rest_FAB3
    (k : χ)
    (hL : Disjoint (Set.range (L k).core)
      ((N k).toAnnularCInfFramedSphere.core '' {w : SphereS2 | |w.1 2 - 1 / 2| ≤ 1 / 8}))
    (hP : Disjoint (Set.range ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core)
      ((N k).toAnnularCInfFramedSphere.core '' {w : SphereS2 | |w.1 2 - 1 / 2| ≤ 1 / 8}))
    (hN : Disjoint (Set.range (((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D).core)
      ((N k).toAnnularCInfFramedSphere.core '' {w : SphereS2 | |w.1 2 - 1 / 2| ≤ 1 / 8}))
    (w₁ w₂ : SphereS2) (hw₁ : |w₁.1 2 - 1 / 2| ≤ 1 / 8)
    (hw₂ : |w₂.1 2| < 3 / 8 ∨ 5 / 8 < w₂.1 2 ∨ w₂.1 2 < -5 / 8) :
    (N k).toAnnularCInfFramedSphere.core w₁ ≠ (N k).toAnnularCInfFramedSphere.core w₂ := by
  have hmem1 : (N k).toAnnularCInfFramedSphere.core w₁ ∈
      ((N k).toAnnularCInfFramedSphere.core '' {w : SphereS2 | |w.1 2 - 1 / 2| ≤ 1 / 8}) :=
    ⟨w₁, hw₁, rfl⟩
  by_cases hB : |w₂.1 2| < 3 / 8
  · -- the belt zone: the neck core point is `L`'s core point
    have hmem : (N k).toAnnularCInfFramedSphere.core w₂ ∈ Set.range (L k).core := by
      refine ⟨⟨doubleBeltMid w₂.1, doubleBeltMid_mem_sphere (by linarith)⟩, ?_⟩
      exact (step3_neckCore_eq_L_core_FAB3 (M := M) (χ := χ) (L := L) (G := G) (N := N) k w₂ hB).symm
    intro hEq
    exact (Set.disjoint_left.mp hL hmem (hEq ▸ hmem1)).elim
  by_cases hPz : 5 / 8 < w₂.1 2
  · -- the north cap zone: the neck core point is the partner's positive push-off core point
    have hmem : (N k).toAnnularCInfFramedSphere.core w₂ ∈
        Set.range ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core := by
      refine ⟨⟨doubleCapNorth w₂.1, doubleCapNorth_mem_sphere (by linarith)⟩, ?_⟩
      exact (step3_neckCore_eq_gPos_core_FAB3 (M := M) (χ := χ) (L := L) (G := G) (N := N) k w₂ (by linarith)).symm
    intro hEq
    exact (Set.disjoint_left.mp hP hmem (hEq ▸ hmem1)).elim
  by_cases hS : w₂.1 2 < -5 / 8
  · -- the south cap zone: the neck core point is the partner's negative push-off core point
    have hmem : (N k).toAnnularCInfFramedSphere.core w₂ ∈
        Set.range (((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D).core := by
      refine ⟨⟨doubleCapSouth w₂.1, doubleCapSouth_mem_sphere (by linarith)⟩, ?_⟩
      exact (step3_neckCore_eq_gNeg_core_FAB3 (M := M) (χ := χ) (L := L) (G := G) (N := N) k w₂ (by linarith)).symm
    intro hEq
    exact (Set.disjoint_left.mp hN hmem (hEq ▸ hmem1)).elim
  exfalso
  rcases hw₂ with hB' | hP' | hS'
  · exact hB hB'
  · exact hPz hP'
  · exact hS hS'

/-- **The `hNeck₂_avoid_rest` clause of `SmoothDoubleTubedCliffordNeckFamily`.**

Symmetric to `step3_hNeck1_avoid_rest_FAB3`, with the *south* neck band. -/
theorem step3_hNeck2_avoid_rest_FAB3
    (k : χ)
    (hL : Disjoint (Set.range (L k).core)
      ((N k).toAnnularCInfFramedSphere.core '' {w : SphereS2 | |w.1 2 + 1 / 2| ≤ 1 / 8}))
    (hP : Disjoint (Set.range ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core)
      ((N k).toAnnularCInfFramedSphere.core '' {w : SphereS2 | |w.1 2 + 1 / 2| ≤ 1 / 8}))
    (hN : Disjoint (Set.range (((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D).core)
      ((N k).toAnnularCInfFramedSphere.core '' {w : SphereS2 | |w.1 2 + 1 / 2| ≤ 1 / 8}))
    (w₁ w₂ : SphereS2) (hw₁ : |w₁.1 2 + 1 / 2| ≤ 1 / 8)
    (hw₂ : |w₂.1 2| < 3 / 8 ∨ 5 / 8 < w₂.1 2 ∨ w₂.1 2 < -5 / 8) :
    (N k).toAnnularCInfFramedSphere.core w₁ ≠ (N k).toAnnularCInfFramedSphere.core w₂ := by
  have hmem1 : (N k).toAnnularCInfFramedSphere.core w₁ ∈
      ((N k).toAnnularCInfFramedSphere.core '' {w : SphereS2 | |w.1 2 + 1 / 2| ≤ 1 / 8}) :=
    ⟨w₁, hw₁, rfl⟩
  by_cases hB : |w₂.1 2| < 3 / 8
  · have hmem : (N k).toAnnularCInfFramedSphere.core w₂ ∈ Set.range (L k).core := by
      refine ⟨⟨doubleBeltMid w₂.1, doubleBeltMid_mem_sphere (by linarith)⟩, ?_⟩
      exact (step3_neckCore_eq_L_core_FAB3 (M := M) (χ := χ) (L := L) (G := G) (N := N) k w₂ hB).symm
    intro hEq
    exact (Set.disjoint_left.mp hL hmem (hEq ▸ hmem1)).elim
  by_cases hPz : 5 / 8 < w₂.1 2
  · have hmem : (N k).toAnnularCInfFramedSphere.core w₂ ∈
        Set.range ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core := by
      refine ⟨⟨doubleCapNorth w₂.1, doubleCapNorth_mem_sphere (by linarith)⟩, ?_⟩
      exact (step3_neckCore_eq_gPos_core_FAB3 (M := M) (χ := χ) (L := L) (G := G) (N := N) k w₂ (by linarith)).symm
    intro hEq
    exact (Set.disjoint_left.mp hP hmem (hEq ▸ hmem1)).elim
  by_cases hS : w₂.1 2 < -5 / 8
  · have hmem : (N k).toAnnularCInfFramedSphere.core w₂ ∈
        Set.range (((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D).core := by
      refine ⟨⟨doubleCapSouth w₂.1, doubleCapSouth_mem_sphere (by linarith)⟩, ?_⟩
      exact (step3_neckCore_eq_gNeg_core_FAB3 (M := M) (χ := χ) (L := L) (G := G) (N := N) k w₂ (by linarith)).symm
    intro hEq
    exact (Set.disjoint_left.mp hN hmem (hEq ▸ hmem1)).elim
  exfalso
  rcases hw₂ with hB' | hP' | hS'
  · exact hB hB'
  · exact hPz hP'
  · exact hS hS'

/-- **The `hNecks_disj` clause of `SmoothDoubleTubedCliffordNeckFamily`.**

The north band `|w.1 2 - 1/2| ≤ 1/8` and the south band `|w.1 2 + 1/2| ≤ 1/8` are the two
*strips* of the double tube (the model's `extMapRaw` sends `3/8 ≤ u 2` to `N.ψ₁` and
`-5/8 ≤ u 2` to `N.ψ₂`), so the clause is the separation of the two strips. It is discharged by
the disjointness of the two band images. -/
theorem step3_hNecks_disj_FAB3
    (k : χ)
    (hsep : Disjoint
      ((N k).toAnnularCInfFramedSphere.core '' {w : SphereS2 | |w.1 2 - 1 / 2| ≤ 1 / 8})
      ((N k).toAnnularCInfFramedSphere.core '' {w : SphereS2 | |w.1 2 + 1 / 2| ≤ 1 / 8}))
    (w₁ w₂ : SphereS2) (hw₁ : |w₁.1 2 - 1 / 2| ≤ 1 / 8) (hw₂ : |w₂.1 2 + 1 / 2| ≤ 1 / 8) :
    (N k).toAnnularCInfFramedSphere.core w₁ ≠ (N k).toAnnularCInfFramedSphere.core w₂ := by
  have hmem1 : (N k).toAnnularCInfFramedSphere.core w₁ ∈
      ((N k).toAnnularCInfFramedSphere.core '' {w : SphereS2 | |w.1 2 - 1 / 2| ≤ 1 / 8}) :=
    ⟨w₁, hw₁, rfl⟩
  have hmem2 : (N k).toAnnularCInfFramedSphere.core w₂ ∈
      ((N k).toAnnularCInfFramedSphere.core '' {w : SphereS2 | |w.1 2 + 1 / 2| ≤ 1 / 8}) :=
    ⟨w₂, hw₂, rfl⟩
  intro hEq
  exact (Set.disjoint_left.mp hsep hmem1 (hEq ▸ hmem2)).elim

end NeckInjectivity

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.step3_northBand_subset_extended_FAB3
#print axioms Poincare4DModern.Outer.step3_southBand_subset_extended_FAB3
#print axioms Poincare4DModern.Outer.step3_hNeck1_inj_FAB3
#print axioms Poincare4DModern.Outer.step3_hNeck2_inj_FAB3
#print axioms Poincare4DModern.Outer.step3_hNeck1_avoid_nearSeam_FAB3
#print axioms Poincare4DModern.Outer.step3_hNeck2_avoid_nearSeam_FAB3
#print axioms Poincare4DModern.Outer.step3_hNeck1_avoid_rest_FAB3
#print axioms Poincare4DModern.Outer.step3_hNeck2_avoid_rest_FAB3
#print axioms Poincare4DModern.Outer.step3_hNecks_disj_FAB3
