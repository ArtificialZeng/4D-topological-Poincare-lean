import Poincare4DModern.Outer.BKKPR20_Step3_FAB3_AlignedPartnerPushoff

/-! **Lane FAB3, part 2: the `L`-vs-partner cancellation clause of the smooth neck family
is an EMPTY SUM, and the partner avoids every inner Whitney boundary.**

`SmoothDoubleTubedCliffordNeckFamily` (defined at
`Outer/BKKPR20_Step3_SmoothDoubleTubeFamily5D.lean:27`) requires, for every pair of indices
`k₁ k₂`, the signed cancellation

```
L_g_cancel : (∑ q : {q : SphereS2 × SphereS2 | (L k₁).core q.1 = gP.core q.2}, …)
           + (∑ q : {q : SphereS2 × SphereS2 | (L k₁).core q.1 = gN.core q.2}, …) = 0
```

This file proves that for the *aligned partner* `G` of the compiled theorem
`exists_step3_alignedPartnerDuals` (S3's lane), both summation sets are **empty**, so the
cancellation is vacuous: no generic perturbation of `G` against `L` is needed at all.

The reason is geometric and now compiled (part 1 of the lane, file
`BKKPR20_Step3_FAB3_AlignedPartnerPushoff.lean`): the partner's framing is disjoint from the
CLOSED raw thick-collar union `⋃ l, closure (C.φ l '' whitneyModelOuterThickOpen)`, while
`L k`'s framing lies inside the OPEN thick-collar image `C.φ k '' whitneyModelOuterThickOpen`
(field `L_sub_thick` of `Step3PreparedNeckInput5D`). This file converts that into the
*summation* form the family clause asks for, and adds the second inclusion needed for the
family's `G_disj_bdy` clause (`b_int l ⊆ C.φ l '' whitneyModelOuterThickOpen`).

Note on the pushoff cores: the core of `G.shiftFrame v₀ r₀` is the PARALLEL PUSHOFF of `G` at
normal offset `v₀` (compiled lemma `shiftFrame_core_eq_parallelPushoff`), not `G.core`. Its point
is nevertheless in the framing range of `G`, which is what the disjointness hypothesis is about. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold BigOperators

/-! ## Section 1: the partner avoids every inner Whitney boundary -/

section PartnerAvoidsCollar

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
  {belt : ι₁ → AnnularCInfFramedSphere M ∅}
  {att : ι₂ → AnnularCInfFramedSphere M ∅} {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
  {pairX : χ → ι₁} {pairY : χ → ι₂}
  {K : Set M}
  (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
    ι₁ ι₂ χ belt att perm p pairX pairY)

/-- **The inner Whitney boundary `b_int l` lies inside the open thick-collar image of collar
`l`.** The boundary map is `C.φ l (whitneyInnerParam q.1)`, and `whitneyInnerParam` lands in
`whitneyModelOuterCollar ⊆ whitneyModelOuterThickOpen`. -/
lemma step3_b_int_subset_thick_FAB3 (l : χ) :
    Set.range (C.b_int l).map ⊆ C.φ l '' whitneyModelOuterThickOpen := by
  rintro _ ⟨q, hq⟩
  refine ⟨whitneyInnerParam q.1, ?_, ?_⟩
  · exact whitneyModelOuterCollar_subset_outerThickOpen'
      (whitneyInnerParam_mem_outerCollar_of_attaching q)
  · show C.φ l (whitneyInnerParam q.1) = _
    exact hq

/-- **The partner's framing is disjoint from every inner Whitney boundary.** This is the
`G_disj_bdy` clause of the family. -/
lemma step3_G_disj_b_int_FAB3
    (G : χ → AnnularCInfFramedSphere M ∅)
    (hG : ∀ k, Disjoint (Set.range (G k).framing)
      (step3ClosedThickCollarUnion_FAB3 C)) :
    ∀ k l : χ, Disjoint (Set.range (G k).framing) (Set.range (C.b_int l).map) := by
  intro k l
  rw [Set.disjoint_left]
  intro x hGw hb
  have hx : x ∈ step3ClosedThickCollarUnion_FAB3 C := by
    have hmem : x ∈ C.φ l '' whitneyModelOuterThickOpen :=
      step3_b_int_subset_thick_FAB3 C l hb
    exact step3_openThickCollarUnion_subset_closed_FAB3 C
      (mem_iUnion.mpr ⟨l, hmem⟩)
  exact Set.disjoint_left.mp (hG k) hGw hx

/-- The core of a positive parallel pushoff is a point of the original framing range. -/
lemma step3_pushoff_core_mem_framing_FAB3
    (G : AnnularCInfFramedSphere M K) (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hball : ‖v₀‖ + r₀ ≤ 1) (w : SphereS2) :
    (G.shiftFrame v₀ r₀ hr₀ hball).core w ∈ Set.range G.framing := by
  rw [AnnularCInfFramedSphere.shiftFrame_core_eq_parallelPushoff G v₀ r₀ hr₀ hball]
  exact G.range_parallelPushoff_subset _ ⟨w, rfl⟩

/-- The core of the reversed parallel pushoff is a point of the original framing range. -/
lemma step3_reversePushoff_core_mem_framing_FAB3
    (G : AnnularCInfFramedSphere M K) (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hball : ‖v₀‖ + r₀ ≤ 1) (w : SphereS2) :
    ((G.shiftFrame v₀ r₀ hr₀ hball).reverseOrientZ4D).core w ∈ Set.range G.framing := by
  rw [AnnularCInfFramedSphere.reverseOrientZ4D_core]
  exact step3_pushoff_core_mem_framing_FAB3 G v₀ r₀ hr₀ hball (reflectZSphereS2 w)

end PartnerAvoidsCollar

/-! ## Section 2: the `L`-vs-partner cancellation is an empty sum -/

section EmptyLGCancel

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
  {belt : ι₁ → AnnularCInfFramedSphere M ∅}
  {att : ι₂ → AnnularCInfFramedSphere M ∅} {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
  {pairX : χ → ι₁} {pairY : χ → ι₂}
  (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
    ι₁ ι₂ χ belt att perm p pairX pairY)
  (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
  (orient : SmoothOrientation4D M)
  (I : Step3PreparedNeckInput5D orient C S_big)

/-- The core of the prepared Clifford sphere is a point of its own framing. -/
lemma step3_L_core_mem_framing_FAB3 (k : χ) (w : SphereS2) :
    (I.L k).core w ∈ Set.range (I.L k).framing :=
  ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩

/-- **The `L`-vs-`gPos` intersection set is EMPTY.** This is the first summand of the family's
`L_g_cancel` clause. -/
lemma step3_L_gPos_set_empty_FAB3
    (G : χ → AnnularCInfFramedSphere M ∅)
    (hG : ∀ k, Disjoint (Set.range (G k).framing)
      (step3ClosedThickCollarUnion_FAB3 C))
    (v₁ : χ → Euc 2) (r₀ : χ → ℝ) (hr₀ : ∀ k, 0 < r₀ k)
    (hb₁ : ∀ k, ‖v₁ k‖ + r₀ k ≤ 1) :
    ∀ (k₁ k₂ : χ),
      {q : SphereS2 × SphereS2 | (I.L k₁).core q.1 =
        ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2} = ∅ := by
  intro k₁ k₂
  ext q
  constructor
  · intro hq
    exfalso
    have hGmem : ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2
        ∈ Set.range (G k₂).framing :=
      step3_pushoff_core_mem_framing_FAB3 (G k₂) (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂) q.2
    have hLmem : (I.L k₁).core q.1 ∈ Set.range (I.L k₁).framing :=
      step3_L_core_mem_framing_FAB3 C S_big orient I k₁ q.1
    have hdisj := step3_L_disjoint_alignedPartner_FAB3 C S_big orient I G hG k₁ k₂
    have hGmem' : (I.L k₁).core q.1 ∈ Set.range (G k₂).framing := by
      rw [hq]
      exact hGmem
    exact Set.disjoint_left.mp hdisj hLmem hGmem'
  · intro hq
    exact False.elim ((Set.mem_empty_iff_false q).mp hq)

/-- **The `L`-vs-`gNeg` intersection set is EMPTY.** This is the second summand of the family's
`L_g_cancel` clause. -/
lemma step3_L_gNeg_set_empty_FAB3
    (G : χ → AnnularCInfFramedSphere M ∅)
    (hG : ∀ k, Disjoint (Set.range (G k).framing)
      (step3ClosedThickCollarUnion_FAB3 C))
    (v₂ : χ → Euc 2) (r₀ : χ → ℝ) (hr₀ : ∀ k, 0 < r₀ k)
    (hb₂ : ∀ k, ‖v₂ k‖ + r₀ k ≤ 1) :
    ∀ (k₁ k₂ : χ),
      {q : SphereS2 × SphereS2 | (I.L k₁).core q.1 =
        ((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D.core q.2} = ∅ := by
  intro k₁ k₂
  ext q
  constructor
  · intro hq
    exfalso
    have hGmem : ((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D.core q.2
        ∈ Set.range (G k₂).framing :=
      step3_reversePushoff_core_mem_framing_FAB3 (G k₂) (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂) q.2
    have hLmem : (I.L k₁).core q.1 ∈ Set.range (I.L k₁).framing :=
      step3_L_core_mem_framing_FAB3 C S_big orient I k₁ q.1
    have hdisj := step3_L_disjoint_alignedPartner_FAB3 C S_big orient I G hG k₁ k₂
    have hGmem' : (I.L k₁).core q.1 ∈ Set.range (G k₂).framing := by
      rw [hq]
      exact hGmem
    exact Set.disjoint_left.mp hdisj hLmem hGmem'
  · intro hq
    exact False.elim ((Set.mem_empty_iff_false q).mp hq)

end EmptyLGCancel

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.step3_b_int_subset_thick_FAB3
#print axioms Poincare4DModern.Outer.step3_G_disj_b_int_FAB3
#print axioms Poincare4DModern.Outer.step3_L_gPos_set_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_L_gNeg_set_empty_FAB3
#print axioms Poincare4DModern.Outer.step3_pushoff_core_mem_framing_FAB3
#print axioms Poincare4DModern.Outer.step3_reversePushoff_core_mem_framing_FAB3
