import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_74_CompactGuardPreservingPass1_4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

lemma cdx24P2_stage1_base_product_continuous
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    Continuous (fun p : Euc 2 × Euc 2 =>
      (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 p)) := by
  let a := S1.B.a k
  let ρ := (S1.ρ k).1
  have he : (fun p : Euc 2 × Euc 2 => (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 p)) =
      fun p : Euc 2 × Euc 2 => (Qv.Q.S.whitney k).extMap
        (euc2ProdToEuc4 (p.1,thinNormalScale ρ (2*a) (2*‖p.1‖) • p.2)) := by
    funext p
    change (Qv.Q.S.whitney k).extMap (preparedThinMap ρ a (euc2ProdToEuc4 (p.1,p.2))) = _
    rw [preparedThinMap_product_eq_v3]
  rw [he]
  exact (Qv.Q.S.whitney k).contMDiff_extMap.continuous.comp
    (euc2ProdToEuc4CLM.continuous.comp (continuous_fst.prodMk
      (((contDiff_thinNormalScale ρ (2*a)).continuous.comp
        (continuous_const.mul continuous_fst.norm)).smul continuous_snd)))

/-- A post-Pass-0/1 map cannot meet a retained-base fibre over the
selected guard. Compactness strengthens this to a positive tangential
AND normal margin, uniformly over the entire compact guard, including
its boundary and both closed normal faces. -/
theorem cdx24P2_postPass01_guard_contact_margin
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ)
    {Z_bdry : Set M} (boxSpec : ∀ k : Qv.Q.S.κ, Cdx24P2CompactGuardSpec Qv Z_bdry k)
    (A : Set (Euc 2)) (hA : IsCompact A)
    (hCover : ∀ u ∈ A, ∀ v : Euc 2, ‖v‖ ≤ 1 →
      (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v)) ∈
        Qv.swarmClosedTorusCarrier k ∪ (boxSpec k).B_box)
    {f : Euc 2 → M} (hf : ContinuousOn f parabLens2D)
    (hfDisj : Disjoint (f '' parabLens2D)
      (extra05_bodyAndNeckSlabObs Qv ∪ s24cLocalFillUnion S1 ∪ ⋃ m, (boxSpec m).B_box)) :
    ∃ (U : Set (Euc 2)) (e : ℝ), IsOpen U ∧ A ⊆ U ∧ 0 < e ∧
      ∀ u ∈ U, ∀ v : Euc 2, ‖v‖ ≤ 1+e →
        (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v)) ∉ f '' parabLens2D := by
  let F : Euc 2 × Euc 2 → M := fun p => (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 p)
  let C := f '' parabLens2D
  have hC : IsClosed C := (isCompact_parabLens2D.image_of_continuousOn hf).isClosed
  have hF : Continuous F := cdx24P2_stage1_base_product_continuous S1 k
  have hSub : A ×ˢ Metric.closedBall (0:Euc 2) 1 ⊆ F ⁻¹' Cᶜ := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩ hh
    rcases hCover u hu v (mem_closedBall_zero_iff.mp hv) with hCar|hBox
    · exact Set.disjoint_left.mp hfDisj hh
        (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k,hCar⟩)))))
    · exact Set.disjoint_left.mp hfDisj hh (Or.inr (Set.mem_iUnion.mpr ⟨k,hBox⟩))
  obtain ⟨U,V,hU,hV,hAU,hBV,hUV⟩ :=
    generalized_tube_lemma hA (isCompact_closedBall (0:Euc 2) 1)
      (hC.isOpen_compl.preimage hF) hSub
  obtain ⟨δ,hδ,hTh⟩ := (isCompact_closedBall (0:Euc 2) 1).exists_thickening_subset_open hV hBV
  refine ⟨U,δ/2,hU,hAU,half_pos hδ,?_⟩
  intro u hu v hv
  apply hUV
  refine ⟨hu,hTh ?_⟩
  by_cases hv1 : ‖v‖ ≤ 1
  · exact Metric.self_subset_thickening hδ _ (mem_closedBall_zero_iff.mpr hv1)
  · have hpos : 0 < ‖v‖ := lt_trans zero_lt_one (lt_of_not_ge hv1)
    let w := ‖v‖⁻¹ • v
    have hw : ‖w‖ = 1 := by
      dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    refine Metric.mem_thickening_iff.mpr ⟨w,mem_closedBall_zero_iff.mpr hw.le,?_⟩
    rw [dist_eq_norm,show v-w = (1-‖v‖⁻¹) • v by dsimp only [w]; rw [sub_smul,one_smul],
      norm_smul,Real.norm_of_nonneg (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hv1))),
      sub_mul,one_mul,inv_mul_cancel₀ hpos.ne']
    linarith

end
#print axioms cdx24P2_stage1_base_product_continuous
#print axioms cdx24P2_postPass01_guard_contact_margin
end Poincare4DModern.Core
