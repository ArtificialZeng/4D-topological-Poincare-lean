import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_83_ActualGuardMeridianCaps4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_56_ConvexGuardSafePaths4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical unitInterval

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

lemma cdx24P2_retainedFibre_clear_localFill_of_local_strict
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (k : Qv.Q.S.κ) {u : Euc 2} (hu : ‖u‖ < 1)
    (hRet : ∀ j, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖)
    (hLoc : ∀ j, ¬ S1.isParTorus k j → (S1.δ k).1 j < ‖u - (S1.C k).u j‖)
    (v : ClosedD2) :
    (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v.1)) ∉ s24cLocalFillUnion S1 := by
  intro hh
  let p : StandardHandle := (⟨u,mem_closedBall_zero_iff.mpr hu.le⟩,v)
  have hy_ret : (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v.1)) ∈ S1.B.swarmRetainedBase S1.ρ k :=
    ⟨handleToEuc4 p,⟨p,hRet,rfl⟩,rfl⟩
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hh
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
  cases hk : S1.kind m j with
  | parallelTorus => simp [hk] at hj
  | localFill =>
    simp only [hk] at hj
    have hnot : ¬ S1.isParTorus m j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus,hk]
    by_cases he : m = k
    · subst m
      rcases hj with ⟨_,⟨q,hq,rfl⟩,hEq⟩
      by_cases hlt : ‖(q.1 : Euc 2) - (S1.C k).u j‖ < (S1.δ k).1 j
      · exact Set.disjoint_left.mp (hCL.hLoc_disj_ret k j hnot)
          ⟨handleToEuc4 q,⟨q,hlt,rfl⟩,hEq⟩ hy_ret
      · have heq : ‖(q.1 : Euc 2) - (S1.C k).u j‖ = (S1.δ k).1 j := le_antisymm hq (not_lt.mp hlt)
        have hqret : ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖(q.1 : Euc 2) - (S1.C k).u m‖ := by
          intro m
          by_cases hmj : m=j
          · rw [hmj,heq]
          · have htri := norm_sub_norm_le ((S1.C k).u j - (S1.C k).u m) ((S1.C k).u j-q.1.1)
            rw [show ((S1.C k).u j-(S1.C k).u m)-((S1.C k).u j-q.1.1)=q.1.1-(S1.C k).u m by abel,
              norm_sub_rev ((S1.C k).u j) q.1.1,heq] at htri
            linarith [(S1.C k).size_gap (S1.δ k) (Ne.symm hmj)]
        have hz := ((S1.B.base k).chartOK (S1.ρ k)).2.2.2.2.1
          ⟨q,hqret,rfl⟩ ⟨p,hRet,rfl⟩ hEq
        have hu_eq : (q.1 : Euc 2) = u := by
          simpa [handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4,p] using
            congrArg (fun z => (euc4ToEuc2Prod z).1) hz
        rw [hu_eq] at heq
        linarith [hLoc j hnot]
    · exact Set.disjoint_left.mp (hCL.hLoc_disj_foreign_stage1 m j k hnot (Ne.symm he)) hj
        (by rw [S1.stage1_thickening_eq k]; exact Or.inl hy_ret)


/-- A retained guard remains protected after every previous label
sweep. Compactness recovers a new extended normal margin and an open
tangential neighborhood relative to the retained parameter set. -/
theorem cdx24P2_retained_guard_contact_margin
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) {A : Set (Euc 2)} (hA : IsCompact A)
    {f : Euc 2 → M} (hf : ContinuousOn f parabLens2D)
    (hfAvoid : Disjoint (f '' parabLens2D) (cdx24P2RetainedGuardAt S1 k A)) :
    ∃ (U : Set (Euc 2)) (e : ℝ), IsOpen U ∧ A ⊆ U ∧ 0 < e ∧
      ∀ u ∈ U, u ∈ {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} →
      ∀ v : Euc 2, ‖v‖ ≤ 1+e →
      (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u,v)) ∉ f '' parabLens2D := by
  let F : Euc 2 × Euc 2 → M := fun p => (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 p)
  let R : Set (Euc 2) := {u | ‖u‖ ≤ 1 ∧ ∀ j, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖}
  let C := f '' parabLens2D
  have hR : IsCompact R := r2b_stage1_Aret_isCompact Qv hLift S1 k
  have hC : IsClosed C := (isCompact_parabLens2D.image_of_continuousOn hf).isClosed
  have hF : Continuous F := cdx24P2_stage1_base_product_continuous S1 k
  have hSub : (A ∩ R) ×ˢ Metric.closedBall (0:Euc 2) 1 ⊆ F ⁻¹' Cᶜ := by
    rintro ⟨u,v⟩ ⟨⟨hu,hr⟩,hv⟩ hh
    exact Set.disjoint_left.mp hfAvoid hh
      ⟨_,⟨(⟨u,mem_closedBall_zero_iff.mpr hr.1⟩,⟨v,hv⟩),⟨hu,hr.2⟩,rfl⟩,rfl⟩
  obtain ⟨U,V,hU,hV,hUR,hBV,hUV⟩ :=
    generalized_tube_lemma (hA.inter_right hR.isClosed) (isCompact_closedBall (0:Euc 2) 1)
      (hC.isOpen_compl.preimage hF) hSub
  obtain ⟨δ,hδ,hTh⟩ := (isCompact_closedBall (0:Euc 2) 1).exists_thickening_subset_open hV hBV
  refine ⟨U ∪ Rᶜ,δ/2,hU.union hR.isClosed.isOpen_compl,?_,half_pos hδ,?_⟩
  · intro u hu
    by_cases h : u ∈ R
    · exact Or.inl (hUR ⟨hu,h⟩)
    · exact Or.inr h
  · intro u hu hr v hv
    have huU : u ∈ U := hu.resolve_right (fun h => h hr)
    apply hUV
    refine ⟨huU,hTh ?_⟩
    by_cases hv1 : ‖v‖ ≤ 1
    · exact Metric.self_subset_thickening hδ _ (mem_closedBall_zero_iff.mpr hv1)
    · have hpos : 0 < ‖v‖ := lt_trans zero_lt_one (lt_of_not_ge hv1)
      let w := ‖v‖⁻¹ • v
      have hw : ‖w‖ = 1 := by
        dsimp only [w]
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),inv_mul_cancel₀ hpos.ne']
      refine Metric.mem_thickening_iff.mpr ⟨w,mem_closedBall_zero_iff.mpr hw.le,?_⟩
      rw [dist_eq_norm,show v-w = (1-‖v‖⁻¹) • v by dsimp only [w]; rw [sub_smul,one_smul],
        norm_smul,Real.norm_of_nonneg (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hv1))),
        sub_mul,one_mul,inv_mul_cancel₀ hpos.ne']
      linarith

end
#print axioms cdx24P2_retainedFibre_clear_localFill_of_local_strict
#print axioms cdx24P2_retained_guard_contact_margin
end Poincare4DModern.Core
