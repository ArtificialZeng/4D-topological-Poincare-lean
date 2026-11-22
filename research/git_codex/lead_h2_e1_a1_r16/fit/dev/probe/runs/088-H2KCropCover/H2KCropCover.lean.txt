import H2KChamberMarks

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem bevelLine_mem_range (b : Bool) {r u : ℝ} (hr : 0 < r)
    (hu : u ∈ Ioo (-r) r) (hs : if b then u ≤ 0 else 0 ≤ u) :
    (u,0) ∈ range (bevelLine b r) := by
  have hm : -1 < u/r := (lt_div_iff₀ hr).2 (by linarith [hu.1])
  have hp : u/r < 1 := (div_lt_iff₀ hr).2 (by linarith [hu.2])
  cases b
  · have hh : 0 ≤ u := hs
    let t : unitInterval := ⟨u/r,div_nonneg hh hr.le,hp.le⟩
    refine ⟨t,Prod.ext ?_ rfl⟩
    change r*(u/r-0) = u
    field_simp <;> ring
  · have hh : u ≤ 0 := hs
    let t : unitInterval := ⟨u/r+1,by linarith,by linarith [div_nonpos_of_nonpos_of_nonneg hh hr.le]⟩
    refine ⟨t,Prod.ext ?_ rfl⟩
    change r*(u/r+1-1) = u
    field_simp <;> ring

theorem sideBandOfBox_covers {O : AnchoredOutput seed} {i : ℕ} {j : Bool × CutRole} {C S : Set (W U)}
    (B : ActualRidgeBox O i j C) (hC : C ⊆ germRegion O i j) (b : Bool)
    (hS : ∀ x ∈ C, ridgeDepth O i j.1 x = 0 →
      (if b then B.depths.cut x ≤ 0 else 0 ≤ B.depths.cut x) → x ∈ S)
    {x : W U} (hx : x ∈ (sideBandOfBox B hC b hS).crop) (hg : ridgeDepth O i j.1 x = 0)
    (hf : if b then B.depths.cut x ≤ 0 else 0 ≤ B.depths.cut x) :
    x ∈ (sideBandOfBox B hC b hS).mark.side := by
  have hh : x ∈ B.localBox.region ∧ B.depths.cut x ∈ Ioo (-B.radius) B.radius := hx
  have hb : B.radius < B.scale := by linarith [B.radius_pos,B.radius_small]
  have ht : ∀ t, bevelLine b B.radius t ∈ depthBox B.scale :=
    bevelLine_inBox b B.radius_pos hb
  change x ∈ stripSet B.localBox (bevelLine b B.radius) ht
  refine (stripSet_iff B.localBox _ ht hh.1).2 ?_
  rw [hg]
  exact bevelLine_mem_range b B.radius_pos hh.2 hf

namespace ChamberSpec
variable {O : AnchoredOutput seed} {i : ℕ} (S : ChamberSpec O i)

theorem lowCrop_cover
    (hsign : ∀ {C : Set (W U)} (D : RidgeDepthData O i (S.lowerEnd,S.upperCut) C),
      C ⊆ germRegion O i (S.lowerEnd,S.upperCut) →
      ∀ x ∈ C, x ∈ S.carrier → D.cut x ≤ 0) :
    capAt O i S.lowerEnd S.carrier ∩ S.lowBand.crop ⊆ S.lowBand.mark.side := by
  intro x hx
  have hcap : x ∈ capAt O i S.lowerEnd S.carrier := hx.1
  have hc : x ∈ S.lowBand.crop := hx.2
  have hg : ridgeDepth O i S.lowerEnd x = 0 := hcap.2
  revert hc
  unfold lowBand
  split
  · intro hc
    apply sideBandOfBox_covers _ _ _ _ hc hg
    exact hsign _ (chosenClearance_spec O i _).2.2 x
      ((chosenBox O i _ ‹_›).source_within hc.1) hcap.1
  · exact fun h => h.elim

theorem highCrop_cover
    (hsign : ∀ {C : Set (W U)} (D : RidgeDepthData O i (!S.lowerEnd,S.lowerCut) C),
      C ⊆ germRegion O i (!S.lowerEnd,S.lowerCut) →
      ∀ x ∈ C, x ∈ S.carrier → 0 ≤ D.cut x) :
    capAt O i (!S.lowerEnd) S.carrier ∩ S.highBand.crop ⊆ S.highBand.mark.side := by
  intro x hx
  have hcap : x ∈ capAt O i (!S.lowerEnd) S.carrier := hx.1
  have hc : x ∈ S.highBand.crop := hx.2
  have hg : ridgeDepth O i (!S.lowerEnd) x = 0 := hcap.2
  revert hc
  unfold highBand
  split
  · intro hc
    apply sideBandOfBox_covers _ _ _ _ hc hg
    exact hsign _ (chosenClearance_spec O i _).2.2 x
      ((chosenBox O i _ ‹_›).source_within hc.1) hcap.1
  · exact fun h => h.elim

theorem boundary_cover
    (hl : capAt O i S.lowerEnd S.carrier ∩ S.lowBand.crop ⊆ S.lowBand.mark.side)
    (hh : capAt O i (!S.lowerEnd) S.carrier ∩ S.highBand.crop ⊆ S.highBand.mark.side) :
    (rawCut O i S.lowerCut ∪ rawCut O i S.upperCut) ∪
      (capAt O i S.lowerEnd S.carrier ∪ capAt O i (!S.lowerEnd) S.carrier) ⊆ S.rawMarking.boundary := by
  intro x hx
  change x ∈ S.lowerFace ∪ (S.lowBand.mark.side ∪ S.highBand.mark.side) ∪ S.upperFace
  rcases hx with (h | h) | (h | h)
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inr (Or.inl h)
  · by_cases hc : x ∈ S.lowBand.crop
    · exact Or.inl (Or.inr (Or.inl (hl ⟨h,hc⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨h,hc⟩))
  · by_cases hc : x ∈ S.highBand.crop
    · exact Or.inl (Or.inr (Or.inr (hh ⟨h,hc⟩)))
    · exact Or.inr (Or.inr ⟨h,hc⟩)

end ChamberSpec
end Poincare4D.H2K
