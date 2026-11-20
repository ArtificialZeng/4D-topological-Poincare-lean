import B1XGroups
import HLFMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.B1X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2F
open H1.Handle DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The actual compact level has an open product, with signed level as the
second coordinate, inside any specified open neighbourhood. -/
theorem neat_level_open_product {A : Set (W U)} (N : H1.NeatFrontier U A)
    (hK : IsCompact {x | N.ρ x = N.c}) {V : Set (W U)} (hV : IsOpen V)
    (hKV : {x | N.ρ x = N.c} ⊆ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ G : Set (W U), IsOpen G ∧ G ⊆ V ∧
      ∃ e : ({x | N.ρ x = N.c} : Set (W U)) × Ioo (-ε) ε ≃ₜ G,
        (∀ x (h0 : (0 : ℝ) ∈ Ioo (-ε) ε), (e (x,⟨0,h0⟩)).val = x.val) ∧
        ∀ q, N.ρ (e q).val = N.c + (q.2 : ℝ) := by
  let K : Set (W U) := {x | N.ρ x = N.c}
  obtain ⟨D⟩ := ha_levelFieldTarget_holds (U := U) A N K hK Subset.rfl
  obtain ⟨R0,hR0,hKR0,ε0,hε0,F,hF,hF0,_,hcurve,hgrp⟩ :=
    hc_uniform_capped_flow D.V D.smooth D.tangent D.compact K hK
  have hFc := hF.continuousOn
  obtain ⟨R1,hR1,hKR1,hR10,ε1,hε1,hε10,hstay⟩ :=
    ha_stay hR0 hFc hF0 hε0 hK hKR0 (D.N0_open.inter hV)
      (fun x hx => ⟨D.K_sub hx,hKV hx⟩)
  obtain ⟨R2,_,hKR2,_,ε2,hε2,hε20,hstay2⟩ :=
    ha_stay hR0 hFc hF0 hε0 hK hKR0 hR1 hKR1
  let ε := min ε1 ε2
  have he : 0 < ε := lt_min hε1 hε2
  have he1 : Ioo (-ε) ε ⊆ Ioo (-ε1) ε1 :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have he2 : Ioo (-ε) ε ⊆ Ioo (-ε2) ε2 :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have he0 : Ioo (-ε) ε ⊆ Ioo (-ε0) ε0 :=
    he1.trans (Ioo_subset_Ioo (neg_le_neg hε10) hε10)
  have hf : ∀ x ∈ R1, ∀ s ∈ Ioo (-ε) ε, N.ρ (F (x,s)) = N.ρ x + s := by
    intro x hx s hs
    have hr := ha_flow_affine (hcurve x) N.ρ
      (fun y _ => N.smooth.mdifferentiableAt (by simp) (x := y))
      (fun t ht => (hstay x hx t ht).1) D.rate s (he1 hs)
    simpa only [hF0,one_mul] using hr
  let G : Set (W U) := R1 ∩ (fun x => N.ρ x - N.c) ⁻¹' Ioo (-ε) ε
  have hG : IsOpen G := hR1.inter (isOpen_Ioo.preimage (N.smooth.continuous.sub continuous_const))
  have hGv : G ⊆ V := by
    intro x hx
    have ht : (0 : ℝ) ∈ Ioo (-ε1) ε1 := ⟨by linarith, hε1⟩
    simpa only [hF0] using (hstay x hx.1 0 ht).2
  let T := K × Ioo (-ε) ε
  have hfG : ∀ q : T, F (q.1.val,q.2.val) ∈ G := by
    intro q
    refine ⟨hstay2 q.1.val (hKR2 q.1.property) _ (he2 q.2.property),?_⟩
    have hlev : N.ρ q.1.val = N.c := q.1.property
    change N.ρ (F (q.1.val,q.2.val)) - N.c ∈ Ioo (-ε) ε
    rw [hf _ (hKR1 q.1.property) _ q.2.property, hlev, add_sub_cancel_left]
    exact q.2.property
  have hneg : ∀ x : G, N.c - N.ρ x.val ∈ Ioo (-ε) ε := by
    intro x
    have hx : N.ρ x.val - N.c ∈ Ioo (-ε) ε := x.property.2
    exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hgK : ∀ x : G, F (x.val,N.c - N.ρ x.val) ∈ K := by
    intro x
    change N.ρ (F (x.val,N.c - N.ρ x.val)) = N.c
    rw [hf _ x.property.1 _ (hneg x)]
    ring
  let e : T ≃ₜ G := {
    toFun := fun q => ⟨F (q.1.val,q.2.val),hfG q⟩
    invFun := fun x => (⟨F (x.val,N.c - N.ρ x.val),hgK x⟩,⟨_,x.property.2⟩)
    left_inv := by
      intro q
      have hlev : N.ρ q.1.val = N.c := q.1.property
      have heq : N.ρ (F (q.1.val,q.2.val)) - N.c = q.2.val := by
        rw [hf _ (hKR1 q.1.property) _ q.2.property,hlev,add_sub_cancel_left]
      apply Prod.ext
      · apply Subtype.ext
        change F (F (q.1.val,q.2.val), N.c - N.ρ (F (q.1.val,q.2.val))) = q.1.val
        rw [← hgrp, show N.c - N.ρ (F (q.1.val,q.2.val)) + q.2.val = 0 by linarith, hF0]
      · exact Subtype.ext heq
    right_inv := by
      intro x
      apply Subtype.ext
      change F (F (x.val,N.c - N.ρ x.val),N.ρ x.val - N.c) = x.val
      rw [← hgrp, show N.ρ x.val - N.c + (N.c - N.ρ x.val) = 0 by ring, hF0]
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact hFc.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
        (fun q => ⟨hR10 (hKR1 q.1.property),he0 q.2.property⟩)
    continuous_invFun := by
      have hρ : Continuous (fun x : G => N.ρ x.val) :=
        N.smooth.continuous.comp continuous_subtype_val
      exact ((hFc.comp_continuous
        (continuous_subtype_val.prodMk (continuous_const.sub hρ))
        (fun x => ⟨hR10 x.property.1,he0 (hneg x)⟩)).subtype_mk _).prodMk
        ((hρ.sub continuous_const).subtype_mk _) }
  refine ⟨ε,he,G,hG,hGv,e,?_,?_⟩
  · intro x h0
    exact hF0 x.val
  · intro q
    have hlev : N.ρ q.1.val = N.c := q.1.property
    exact (hf _ (hKR1 q.1.property) _ q.2.property).trans (by rw [hlev])

end Poincare4D.B1X
