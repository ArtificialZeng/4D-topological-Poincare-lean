import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_60_ExitStripMargin4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The full adjusted horizontal face determines a positive extension
width in the actual base chart. Any regular exit-turn model with the
explicit coordinate bounds then lifts in that very same certified
strip, without assuming an independently chosen corridor. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

theorem cdx25B_exitFace_margin
    (Ψ Ψ_adj : SmoothEucDiffeo 2) (y R : ℝ) {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (Φ : Euc4 → Euc4)
    (hOut : ∀ q : attachingRegion,
      Φ (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        euc2ProdToEuc4 (Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1/4:ℝ),y+δ*q.1.2.1 1]),
          (R-δ*q.1.2.1 0) • q.1.1.1))
    (hStrip : ∀ p ∈ cdx25B_annulus, 9/8 ≤ ‖(euc4ToEuc2Prod p).1‖ →
      (euc4ToEuc2Prod (Φ p)).1 ∈ Ψ.toEquiv ''
        {v : Euc 2 | |v 0| ≤ 1/4+d/2 ∧ |v 1-y| ≤ d/2}) :
    ∃ d_exit : ℝ, 0 < d_exit ∧
      ∀ p : Euc 2, -(1/4:ℝ)-d_exit ≤ p 0 → p 0 ≤ -(1/4:ℝ) →
        |p 1-y| ≤ δ → Ψ_adj.toEquiv p ∈ Ψ.toEquiv ''
          {v : Euc 2 | |v 0| ≤ 1/4+d ∧ |v 1-y| ≤ d} := by
  apply cdx25B_leftStrip_margin Ψ Ψ_adj y hd
  intro a ha
  let w : Euc 2 := WithLp.toLp 2 ![0,(a-y)/δ]
  have hw : ‖w‖ ≤ 1 := by
    have habs : |(a-y)/δ| ≤ 1 := by
      rw [abs_div,abs_of_pos hδ]
      exact (div_le_iff₀ hδ).mpr (by simpa using ha)
    have hsq : ‖w‖^2 = ((a-y)/δ)^2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [w, Real.norm_eq_abs]
      rw [← abs_div,sq_abs]
    nlinarith [norm_nonneg w,abs_nonneg ((a-y)/δ),sq_abs ((a-y)/δ)]
  let q : attachingRegion := ⟨(extra05E_baseAttPt.1.1,⟨w,mem_closedBall_zero_iff.mpr hw⟩),
    extra05E_baseAttPt.2⟩
  let p := euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)
  have hp : p ∈ cdx25B_annulus := cdx25B2_param_mem (by norm_num) le_rfl q
  have hr : ‖(euc4ToEuc2Prod p).1‖ = 3/2 := by
    dsimp [p]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2),
      mem_sphere_zero_iff_norm.mp q.2,mul_one]
  have h := hStrip p hp (by rw [hr]; norm_num)
  rw [show Φ p = _ from hOut q,euc4ToEuc2Prod_euc2ProdToEuc4] at h
  have ha' : y+δ*q.1.2.1 1 = a := by
    change y+δ*((a-y)/δ) = a
    field_simp
    ring
  rwa [ha'] at h

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

set_option maxHeartbeats 1800000 in
theorem cdx25B_exit_model_carrier_lift
    {Z_body : Set M} {k : Qv.Q.S.κ}
    {Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k}
    {j : Fin (S1.C k).g} {z : BoundaryS1} {T : ℝ} {W : Set M}
    (A : Cdx25BTurnReadyChart M) (hA : A.CarrierValid Z_body k Sph j z T W)
    {V : Set Euc4} {Ξ : Euc4 → Euc4}
    (hV : IsOpen V) (hsub : cdx25B_annulus ⊆ V)
    (hcd : ContDiffOn ℝ ∞ Ξ V)
    (hbij : ∀ p ∈ V, Function.Bijective (fderiv ℝ Ξ p))
    (hinj : InjOn Ξ cdx25B_annulus)
    (hBand : Ξ '' cdx25B_annulus ⊆ cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band) :
    ∃ E : Cdx25B2RegularAnnulus M,
      E.F = A.Frel ∘ Ξ ∧
      E.F '' cdx25B_annulus ⊆ W ∧
      Disjoint (E.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_body ∪
        (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
        (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
      Disjoint (E.F '' cdx25B_annulus) (s2bLocalFillGropeUnion S1 ∪
        ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) ∧
      Disjoint (E.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) := by
  obtain ⟨hFrel,ht,htT,hd,he,hRlo,hRhi,hΨA,hΨB,hSourceGerm,hArrivalEq,hAU,hDom,hAcd,hAbij,hAinj,
    hBandClear,hBandSphere,hArrivalSphere,hArrivalObs⟩ := hA
  have hSub : Ξ '' cdx25B_annulus ⊆ A.U := hBand.trans (subset_union_left.trans hDom)
  obtain ⟨hU,hEcd,hEbij⟩ := cdx25B2_precomp_regular hV hAU hAcd hAbij hcd hbij
  let E : Cdx25B2RegularAnnulus M := {
    U := V ∩ Ξ ⁻¹' A.U
    F := A.Frel ∘ Ξ
    hU := hU
    hSub := fun p hp => ⟨hsub hp,hSub ⟨p,hp,rfl⟩⟩
    hcd := hEcd
    hbij := hEbij
    hinj := fun a ha b hb eq => hinj ha hb (hAinj (hSub ⟨a,ha,rfl⟩) (hSub ⟨b,hb,rfl⟩) eq) }
  have hImg : E.F '' cdx25B_annulus ⊆ A.Frel '' cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨Ξ p,hBand ⟨p,hp,rfl⟩,rfl⟩
  have hClear := hBandClear.mono_left hImg
  refine ⟨E,rfl,?_,?_,?_,?_⟩
  · intro p hp
    by_contra hn
    exact Set.disjoint_left.mp hClear hp (Or.inl (Or.inl (Or.inl (Or.inr hn))))
  · refine hClear.mono_right ?_
    intro p hp
    rcases hp with ((hK | hB) | hS) | hD
    · left; left; left; left; left; left; left; exact hK
    · left; left; left; left; left; left; right; exact hB
    · exact Or.inl (Or.inr hS)
    · obtain ⟨m,hm⟩ := mem_iUnion.mp hD
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)] at hm
      rcases hm with hn | ⟨u,_,hu⟩
      · by_cases he' : m = k
        · exact Or.inr (he' ▸ hn)
        · left; left; left; left; right
          exact mem_iUnion.mpr ⟨⟨m,he'⟩,hn⟩
      · left; left; left; left; left; right
        exact mem_iUnion.mpr ⟨m,Or.inr ⟨u,hu⟩⟩
  · refine Disjoint.union_right ?_ ?_
    · exact hClear.mono_right (fun _ h => Or.inl (Or.inl (Or.inr (Or.inl h))))
    · rw [Set.disjoint_left]
      intro p hp hc
      obtain ⟨l,hl⟩ := mem_iUnion.mp hc
      by_cases hel : l = k
      · subst l
        rcases cdx25B_ownCollar_sub_half_union_retained (S1 := S1) k hl with hHalf | hRet
        · exact Set.disjoint_left.mp hClear hp (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hHalf)))))
        · have hStage : p ∈ (S1.T k).stage.toThickened.thickening := by
            rw [S1.stage1_thickening_eq]; exact Or.inl hRet
          exact Set.disjoint_left.mp hClear hp (Or.inl (Or.inr (mem_iUnion.mpr ⟨k,hStage⟩)))
      · exact Set.disjoint_left.mp hClear hp
          (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨l,hel⟩,hl⟩))))))
  · rw [Set.disjoint_left]
    rintro p hp ⟨b,hb⟩
    by_cases hOpen : (b.1 : Euc 2) ∈ OpenD2
    · exact Set.disjoint_left.mp hBandSphere (hImg hp) ⟨b,hOpen,hb⟩
    have hn : ‖(b.1 : Euc 2)‖ = 1 := le_antisymm
      (mem_closedBall_zero_iff.mp b.1.2) (le_of_not_gt fun h => hOpen (mem_ball_zero_iff.mpr h))
    let q : attachingRegion := ⟨b,mem_sphere_zero_iff_norm.mpr hn⟩
    let c := euc2ProdToEuc4 (Sph.x_hit.1+Sph.ρ_punc • q.1.2.1,(1+Sph.ε_punc) • q.1.1.1)
    have hc : c ∈ cdx25B_turnArrival Sph := by
      refine ⟨_,⟨?_,?_⟩,rfl⟩
      · rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
          Real.norm_of_nonneg Sph.hρ_pos.le]
        exact mul_le_of_le_one_right Sph.hρ_pos.le (mem_closedBall_zero_iff.mp q.1.2.2)
      · change 1 < ‖(1+Sph.ε_punc) • q.1.1.1‖ ∧ ‖(1+Sph.ε_punc) • q.1.1.1‖ ≤ 1+Sph.ε_punc
        rw [norm_smul,Real.norm_of_nonneg (by linarith [Sph.hε_pos]),mem_sphere_zero_iff_norm.mp q.2,mul_one]
        exact ⟨by linarith [Sph.hε_pos],le_rfl⟩
    have hcEq : A.Frel c = Sph.b_punc.map q := by
      rw [hFrel,Sph.hb_punc_eq]
      change (S1.B.base k).F (S1.ρ k) (A.H.toEquiv c) = _
      apply congrArg ((S1.B.base k).F (S1.ρ k))
      exact hArrivalEq _ _ (by
        rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
          Real.norm_of_nonneg Sph.hρ_pos.le]
        exact mul_le_of_le_one_right Sph.hρ_pos.le (mem_closedBall_zero_iff.mp q.1.2.2))
    obtain ⟨a,ha,haEq⟩ := hp
    have hEq : Ξ a = c := hAinj (hSub ⟨a,ha,rfl⟩) (hDom (Or.inr hc))
      (haEq.trans (hb.symm.trans ((Sph.D_sph.disc.agrees_boundary q).trans hcEq.symm)))
    have haBand := hBand ⟨a,ha,rfl⟩
    rw [hEq] at haBand
    obtain ⟨⟨u,v⟩,⟨_,hv⟩,hev⟩ := haBand
    have heqv : v = (1+Sph.ε_punc) • q.1.1.1 := by
      have h := congrArg (fun x : Euc4 => (euc4ToEuc2Prod x).2) hev
      simpa only [c,euc4ToEuc2Prod_euc2ProdToEuc4] using h
    change A.R-A.e_band ≤ ‖v‖ ∧ ‖v‖ ≤ A.R+A.e_band at hv
    rw [heqv,norm_smul,Real.norm_of_nonneg (by linarith [Sph.hε_pos]),
      mem_sphere_zero_iff_norm.mp q.2,mul_one] at hv
    linarith [hv.2]

end
#print axioms cdx25B_exitFace_margin
#print axioms cdx25B_exit_model_carrier_lift
end Poincare4DModern.Core
