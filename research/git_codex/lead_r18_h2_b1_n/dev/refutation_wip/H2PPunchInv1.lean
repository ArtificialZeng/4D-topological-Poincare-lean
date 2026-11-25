import H2PPunchInv5

/-! Preservation of H1 invariant `Inv1` (no compact connected component) when
punching out an interior 5-ball `B.openBall` from a closed tail `A`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H1.Handle H1.Handle.H1F H2K B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

namespace ShellChartBall

variable (B : ShellChartBall U)

theorem inv1_sdiff_openBall {A : Set (W U)} (hA : IsClosed A) (hsub : B.outerOpen ⊆ interior A)
    (h1 : H1.Inv1 A) : H1.Inv1 (A \ B.openBall) := by
  intro x hC_cpt
  have hBsub : B.ball ⊆ interior A :=
    (B.ball_subset_midClosed.trans B.midClosed_subset_outerOpen).trans hsub
  let C' : Set (W U) := Subtype.val '' (connectedComponent x : Set (A \ B.openBall : Set (W U)))
  have hC'_cpt : IsCompact C' := hC_cpt.image continuous_subtype_val
  let xA : A := ⟨x.val, x.property.1⟩
  let D : Set (W U) := Subtype.val '' (connectedComponent xA : Set A)
  have hD_conn : IsConnected D :=
    (isConnected_connectedComponent (x := xA)).image Subtype.val continuous_subtype_val.continuousOn
  have hD_closed : IsClosed D :=
    hA.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hD_sub_A : D ⊆ A := by rintro _ ⟨y, _, rfl⟩; exact y.property
  have hD_sdiff_conn : IsConnected (D \ B.openBall) := by
    refine ⟨⟨x.val, ⟨xA, mem_connectedComponent, rfl⟩, x.property.2⟩, ?_⟩
    by_cases hmeet : (D ∩ B.ball).Nonempty
    · obtain ⟨z, ⟨zA, hzD, rfl⟩, hzB⟩ := hmeet
      have hB_in_D : B.ball ⊆ D := by
        have hB_sub_A : B.ball ⊆ A := hBsub.trans interior_subset
        have hB_in_cc : (Subtype.val ⁻¹' B.ball : Set A) ⊆ connectedComponent xA := by
          have hc : IsPreconnected (Subtype.val ⁻¹' B.ball : Set A) := by
            have heq : (Subtype.val ⁻¹' B.ball : Set A) =
                (fun y : B.ball => (⟨y.val, hB_sub_A y.property⟩ : A)) '' univ := by
              ext w; exact ⟨fun hw => ⟨⟨w.val, hw⟩, trivial, rfl⟩, fun ⟨y, _, hy⟩ => by rw [← hy]; exact y.property⟩
            rw [heq]
            haveI : PreconnectedSpace B.ball := isPreconnected_iff_preconnectedSpace.1 B.ball_isConnected.isPreconnected
            exact isPreconnected_univ.image _ (continuous_subtype_val.subtype_mk _).continuousOn
          have hsub_z := hc.subset_connectedComponent hzB
          rwa [connectedComponent_eq hzD] at hsub_z
        intro w hw; exact ⟨⟨w, hB_sub_A hw⟩, hB_in_cc hw, rfl⟩
      intro U₁ U₂ hU₁ hU₂ hcov hne₁ hne₂
      by_contra hdis
      rw [Set.not_nonempty_iff_eq_empty] at hdis
      have hS_sub : B.sphere ⊆ D \ B.openBall := fun w hw =>
        ⟨hB_in_D (B.ball_sdiff_openBall.symm ▸ hw).1, (B.ball_sdiff_openBall.symm ▸ hw).2⟩
      have hS_or : B.sphere ⊆ U₁ ∨ B.sphere ⊆ U₂ := by
        by_contra hnot; push Not at hnot
        obtain ⟨⟨s1, hs1, hns1⟩, ⟨s2, hs2, hns2⟩⟩ := hnot
        have hs1_2 : s1 ∈ U₂ := (hcov (hS_sub hs1)).resolve_left hns1
        have hs2_1 : s2 ∈ U₁ := (hcov (hS_sub hs2)).resolve_right hns2
        obtain ⟨w, hwS, hw1, hw2⟩ := B.sphere_isConnected.isPreconnected U₁ U₂ hU₁ hU₂
          (hS_sub.trans hcov) ⟨s2, hs2, hs2_1⟩ ⟨s1, hs1, hs1_2⟩
        have : w ∈ (D \ B.openBall) ∩ (U₁ ∩ U₂) := ⟨hS_sub hwS, hw1, hw2⟩
        rw [hdis] at this; exact this
      have hstep (A₁ A₂ : Set (W U)) (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂)
          (hcov' : D \ B.openBall ⊆ A₁ ∪ A₂) (hdisA : (D \ B.openBall) ∩ (A₁ ∩ A₂) = ∅)
          (hSA₁ : B.sphere ⊆ A₁) (hneA₂ : ((D \ B.openBall) ∩ A₂).Nonempty) : False := by
        let V₁ := A₁ ∪ B.openBall
        let V₂ := A₂ \ B.ball
        have hV₁ : IsOpen V₁ := hA₁.union B.isOpen_openBall
        have hV₂ : IsOpen V₂ := hA₂.sdiff B.isCompact_ball.isClosed
        have hDcov : D ⊆ V₁ ∪ V₂ := fun w hwD => by
          by_cases hwo : w ∈ B.openBall
          · exact Or.inl (Or.inr hwo)
          · by_cases hwb : w ∈ B.ball
            · exact Or.inl (Or.inl (hSA₁ (B.ball_sdiff_openBall ▸ ⟨hwb, hwo⟩)))
            · rcases hcov' ⟨hwD, hwo⟩ with h1' | h2'
              · exact Or.inl (Or.inl h1')
              · exact Or.inr ⟨h2', hwb⟩
        have hDV₁ : (D ∩ V₁).Nonempty := ⟨B.center, hB_in_D (B.openBall_subset_ball B.center_mem_openBall), Or.inr B.center_mem_openBall⟩
        have hDV₂ : (D ∩ V₂).Nonempty := by
          obtain ⟨w, ⟨hwD, hwo⟩, hw2⟩ := hneA₂
          refine ⟨w, hwD, hw2, fun hwb => ?_⟩
          have hw1 : w ∈ A₁ := hSA₁ (B.ball_sdiff_openBall ▸ ⟨hwb, hwo⟩)
          have : w ∈ (D \ B.openBall) ∩ (A₁ ∩ A₂) := ⟨⟨hwD, hwo⟩, hw1, hw2⟩
          rw [hdisA] at this; exact this
        obtain ⟨w, hwD, hw1, hw2, hwnb⟩ := hD_conn.isPreconnected V₁ V₂ hV₁ hV₂ hDcov hDV₁ hDV₂
        have hwo : w ∉ B.openBall := fun ho => hwnb (B.openBall_subset_ball ho)
        have hwa1 : w ∈ A₁ := hw1.resolve_right hwo
        have : w ∈ (D \ B.openBall) ∩ (A₁ ∩ A₂) := ⟨⟨hwD, hwo⟩, hwa1, hw2⟩
        rw [hdisA] at this; exact this
      rcases hS_or with h1' | h2'
      · exact hstep U₁ U₂ hU₁ hU₂ hcov hdis h1' hne₂
      · exact hstep U₂ U₁ hU₂ hU₁ (by rwa [union_comm]) (by rwa [inter_comm U₂ U₁]) h2' hne₁
    · have heq : D \ B.openBall = D := sdiff_eq_left.2 (disjoint_left.2 fun w hwD hwo =>
        hmeet ⟨w, hwD, B.openBall_subset_ball hwo⟩)
      rw [heq]; exact hD_conn.isPreconnected
  have hD_sdiff_sub : D \ B.openBall ⊆ C' := by
    let S : Set (A \ B.openBall : Set (W U)) := Subtype.val ⁻¹' (D \ B.openBall)
    have hS_conn : IsPreconnected S := by
      have himg : (Subtype.val : (A \ B.openBall : Set (W U)) → W U) ⁻¹' (D \ B.openBall) =
          (fun w : (D \ B.openBall : Set (W U)) => (⟨w.val, hD_sub_A w.property.1, w.property.2⟩ : (A \ B.openBall : Set (W U)))) '' univ := by
        ext w; exact ⟨fun hw => ⟨⟨w.val, hw⟩, trivial, rfl⟩, fun ⟨z, _, hz⟩ => by rw [← hz]; exact z.property⟩
      rw [show S = _ from himg]
      haveI : PreconnectedSpace (D \ B.openBall : Set (W U)) := isPreconnected_iff_preconnectedSpace.1 hD_sdiff_conn.isPreconnected
      exact isPreconnected_univ.image _ (continuous_subtype_val.subtype_mk _).continuousOn
    have hxS : x ∈ S := ⟨⟨xA, mem_connectedComponent, rfl⟩, x.property.2⟩
    intro w hw
    exact ⟨⟨w, hD_sub_A hw.1, hw.2⟩, hS_conn.subset_connectedComponent hxS hw, rfl⟩
  have hD_sub : D ⊆ C' ∪ B.ball := fun w hw => by
    by_cases hwo : w ∈ B.openBall
    · exact Or.inr (B.openBall_subset_ball hwo)
    · exact Or.inl (hD_sdiff_sub ⟨hw, hwo⟩)
  have hD_cpt : IsCompact D := (hC'_cpt.union B.isCompact_ball).of_isClosed_subset hD_closed hD_sub
  exact h1 xA (isCompact_iff_isCompact_univ.2 (by
    have h1' : IsCompact (Subtype.val ⁻¹' D : Set A) :=
      hA.isClosedEmbedding_subtypeVal.isCompact_preimage hD_cpt
    have heq : (Subtype.val ⁻¹' D : Set A) = connectedComponent xA := by
      ext y; exact ⟨fun ⟨z, hz, hzy⟩ => (Subtype.ext hzy.symm) ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩
    rw [heq] at h1'; exact isCompact_iff_isCompact_univ.1 h1'))

end ShellChartBall

end Poincare4D.H2N
