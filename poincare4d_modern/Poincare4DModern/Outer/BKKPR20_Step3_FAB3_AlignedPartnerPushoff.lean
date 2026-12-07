import Poincare4DModern.Outer.BKKPR20_Step3_PartnerDualClearance5D
import Poincare4DModern.Outer.BKKPR20_Step3_PreparedNeckWitness5D
import Poincare4DModern.Outer.BKKPR20_Step3_SmoothDoubleTubeModel5D
import Poincare4DModern.Outer.BKKPR20_Step3_ImmersedPushoffAndArc5D

/-! **Lane FAB3: the aligned partner is disjoint from the prepared Clifford spheres, and the
paired pushoff family is locally finite.**

The aligned partner `G` produced by S3's `exists_step3_alignedPartnerDuals` has its whole
framing disjoint from the closed raw thick-collar union
`⋃ l, closure (C.φ l '' whitneyModelOuterThickOpen)`. The prepared Clifford spheres `L k` live
INSIDE the thick-collar images (field `L_sub_thick`). Consequently

* every intersection set `L k₁` against a partner pushoff is EMPTY, so the signed cancellation
  `L_g_cancel` of `SmoothDoubleTubedCliffordNeckFamily` is a sum over the empty set — no
  generic perturbation of `G` against `L` is needed at all.

The prepared Whitney DISC cores are a different matter: the inner core
`C.φ k (whitneyInnerCoreEuc4 u)` has `‖u‖ ≤ 1/8`, i.e. it lies in the inner HOLE of the
collar, strictly inside the collar radius, so the partner does meet the disc core. That is the
genuine transverse hit the double tube is built around, and `disc_g_cancel` is a real signed
cancellation, handled by the compiled opposite-sign pushoff theorem.

The second half of the lane's piece is the *locally finite paired pushoff family*: the two
opposite-sign pushoffs `G.shiftFrame v₁ r₀` and `(G.shiftFrame v₂ r₀).reverseOrientZ4D` are
parallel copies of the same framed immersed sphere, so their framing families are contained in
the framing family of `G` itself, and hence locally finite. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold BigOperators

/-! ## Section 1: the aligned partner avoids the whole prepared collar union -/

section PartnerDisjoint

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
  {belt : ι₁ → AnnularCInfFramedSphere M ∅}
  {att : ι₂ → AnnularCInfFramedSphere M ∅} {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
  {pairX : χ → ι₁} {pairY : χ → ι₂}
  (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
    ι₁ ι₂ χ belt att perm p pairX pairY)

/-- The union of the closed thick-collar images. -/
def step3ClosedThickCollarUnion_FAB3
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY) : Set M :=
  ⋃ l : χ, closure (C.φ l '' whitneyModelOuterThickOpen)

/-- The closed thick-collar union is closed: each closure is closed and the collar family is
locally finite. -/
lemma step3ClosedThickCollarUnion_isClosed_FAB3 : IsClosed (step3ClosedThickCollarUnion_FAB3 C) :=
  C.φ_lf.closure.isClosed_iUnion fun _ => isClosed_closure

/-- The open thick-collar union `⋃ l, C.φ l '' whitneyModelOuterThickOpen` is contained in the
closed thick-collar union. -/
lemma step3_openThickCollarUnion_subset_closed_FAB3 :
    (⋃ l : χ, C.φ l '' whitneyModelOuterThickOpen) ⊆
      step3ClosedThickCollarUnion_FAB3 C := by
  intro x hx
  rcases mem_iUnion.mp hx with ⟨l, hl⟩
  exact mem_iUnion.mpr ⟨l, subset_closure hl⟩

/-- The prepared Clifford sphere `L k` lies in the open thick-collar image of the SAME collar
`k`. This is the field `L_sub_thick` of `Step3PreparedNeckInput5D`. -/
lemma step3_L_sub_thick_FAB3
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (orient : SmoothOrientation4D M)
    (I : Step3PreparedNeckInput5D orient C S_big) :
    ∀ k, Set.range (I.L k).framing ⊆ C.φ k '' whitneyModelOuterThickOpen :=
  I.L_sub_thick

/-- The prepared Whitney disc core is `C.φ k (whitneyInnerCoreEuc4 u)` on the outer collar
(`disc_core_col`). Note that `whitneyInnerCoreEuc4 u` has `‖u‖ ≤ 1/8`, so the inner core lies
in the inner HOLE of the collar, not in the collar itself. -/
lemma step3_disc_core_col_FAB3
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (orient : SmoothOrientation4D M)
    (I : Step3PreparedNeckInput5D orient C S_big) :
    ∀ (k : χ) (u : ClosedD2), 63 / 64 ≤ ‖(u : Euc 2)‖ →
      (I.discCInf k).core u = C.φ k (whitneyInnerCoreEuc4 u.1) :=
  I.disc_core_col

/-- **EMPTINESS for the prepared Clifford spheres (core claim of the lane).**
The prepared Clifford sphere `L k₁` does not meet the partner `G k₂` at all — because the
partner framing avoids the closed thick-collar union while `L` lies inside it. -/
lemma step3_L_disjoint_alignedPartner_FAB3
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (orient : SmoothOrientation4D M)
    (I : Step3PreparedNeckInput5D orient C S_big)
    (G : χ → AnnularCInfFramedSphere M ∅)
    (hG : ∀ k, Disjoint (Set.range (G k).framing)
      (step3ClosedThickCollarUnion_FAB3 C)) :
    ∀ (k₁ k₂ : χ), Disjoint (Set.range (I.L k₁).framing) (Set.range (G k₂).framing) := by
  intro k₁ k₂
  rw [Set.disjoint_left]
  intro x hLw hGw
  -- `L k₁`'s framing lies in the open thick-collar image of collar `k₁`.
  have hL : x ∈ step3ClosedThickCollarUnion_FAB3 C := by
    rcases step3_L_sub_thick_FAB3 C S_big orient I k₁ hLw with ⟨y, hy, rfl⟩
    exact step3_openThickCollarUnion_subset_closed_FAB3 C
      (mem_iUnion.mpr ⟨k₁, ⟨y, hy, rfl⟩⟩)
  exact Set.disjoint_left.mp (hG k₂) hGw hL

/-- The core-level form of the emptiness: no point of the `L k₁` core equals a point of the
`G k₂` core. -/
lemma step3_L_core_ne_G_core_FAB3
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (orient : SmoothOrientation4D M)
    (I : Step3PreparedNeckInput5D orient C S_big)
    (G : χ → AnnularCInfFramedSphere M ∅)
    (hG : ∀ k, Disjoint (Set.range (G k).framing)
      (step3ClosedThickCollarUnion_FAB3 C)) :
    ∀ (k₁ k₂ : χ) (w₁ w₂ : SphereS2),
      (I.L k₁).core w₁ ≠ (G k₂).core w₂ := by
  intro k₁ k₂ w₁ w₂ hEq
  have hGw : (G k₂).core w₂ ∈ Set.range (G k₂).framing :=
    ⟨(w₂, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  -- the common point is `(G k₂).core w₂`, which by `hEq` is also `(I.L k₁).core w₁`
  have hLw : (G k₂).core w₂ ∈ Set.range (I.L k₁).framing := by
    rw [hEq.symm]
    exact ⟨(w₁, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  exact (Set.disjoint_left.mp
    (step3_L_disjoint_alignedPartner_FAB3 C S_big orient I G hG k₁ k₂) hLw) hGw

end PartnerDisjoint

/-! ## Section 2: the paired pushoff family is locally finite -/

section PairedPushoff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M}

/-- The framing family of a single parallel pushoff is contained in the framing family of the
original framed sphere. -/
lemma step3_pushoff_framing_subset_FAB3
    (G : AnnularCInfFramedSphere M K)
    (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1) :
    Set.range (G.shiftFrame v₀ r₀ hr₀ hball).framing ⊆ Set.range G.framing :=
  G.shiftFrame_range_subset v₀ r₀ hr₀ hball

/-- The framing family of the *reversed* parallel pushoff is also contained in the framing
family of the original framed sphere: `reverseOrientZ4D` preserves the framing range and
`shiftFrame` only shrinks it. -/
lemma step3_reversePushoff_framing_subset_FAB3
    (G : AnnularCInfFramedSphere M K)
    (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hball : ‖v₀‖ + r₀ ≤ 1) :
    Set.range (G.shiftFrame v₀ r₀ hr₀ hball).reverseOrientZ4D.framing ⊆
      Set.range G.framing := by
  rw [AnnularCInfFramedSphere.reverseOrientZ4D_range_framing]
  exact G.shiftFrame_range_subset v₀ r₀ hr₀ hball

/-- **The paired pushoff family is locally finite.** The two opposite-sign pushoffs of each
partner are parallel copies of the same framed immersed sphere, so both framing families are
contained in the partner framing family, which is locally finite by hypothesis. -/
lemma step3_pairedPushoff_locallyFinite_FAB3
    {χ : Type} {K : Set M}
    (G : χ → AnnularCInfFramedSphere M K)
    (v₁ v₂ : χ → Euc 2) (r₀ : χ → ℝ) (hr₀ : ∀ k, 0 < r₀ k)
    (hb₁ : ∀ k, ‖v₁ k‖ + r₀ k ≤ 1) (hb₂ : ∀ k, ‖v₂ k‖ + r₀ k ≤ 1)
    (hG : LocallyFinite (fun k => Set.range (G k).framing)) :
    LocallyFinite (fun k =>
      Set.range ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).framing) ∧
    LocallyFinite (fun k =>
      Set.range ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.framing) := by
  refine ⟨hG.subset fun k => ?_, hG.subset fun k => ?_⟩
  · exact step3_pushoff_framing_subset_FAB3 (G k) (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)
  · exact step3_reversePushoff_framing_subset_FAB3 (G k) (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)

end PairedPushoff

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.step3_L_disjoint_alignedPartner_FAB3
#print axioms Poincare4DModern.Outer.step3_L_core_ne_G_core_FAB3
#print axioms Poincare4DModern.Outer.step3_pairedPushoff_locallyFinite_FAB3
