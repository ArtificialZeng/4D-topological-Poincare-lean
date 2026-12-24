import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_47_CarrierTurnReady4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Lift the full Euclidean framing turn on the carrier-only wide body
route. In addition to exact-core avoidance, export all actual local-fill
carriers and every full outer collar, as required by the direct assembly. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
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

set_option maxHeartbeats 1600000 in
theorem cdx25B_lift_carrier_turn_model
    {Z_body : Set M} {k : Qv.Q.S.κ}
    {Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k}
    {j : Fin (S1.C k).g} {z : BoundaryS1} {T : ℝ} {W : Set M}
    (A : Cdx25BTurnReadyChart M) (hA : A.CarrierValid Z_body k Sph j z T W)
    {V : Set Euc4} {Φ : Euc4 → Euc4}
    (hV : IsOpen V) (hsub : cdx25B_annulus ⊆ V)
    (hcd : ContDiffOn ℝ ∞ Φ V)
    (hbij : ∀ p ∈ V, Function.Bijective (fderiv ℝ Φ p))
    (hinj : Set.InjOn Φ cdx25B_annulus)
    (hImg : Φ '' cdx25B_annulus ⊆ cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band ∪ cdx25B_turnArrival Sph)
    (hIn : ∀ q : attachingRegion, Φ (handleToEuc4 q.1) =
      euc2ProdToEuc4 (Sph.x_hit.1+Sph.ρ_punc • q.1.2.1,(1+Sph.ε_punc) • q.1.1.1)) :
    let Frel := A.Frel
    let U := V ∩ Φ ⁻¹' A.U
    let F := Frel ∘ Φ
    IsOpen U ∧ cdx25B_annulus ⊆ U ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U ∧
      (∀ p ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F p) ∘ F) p)) ∧
      Set.InjOn F cdx25B_annulus ∧
      (∀ q : attachingRegion, F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
      F '' cdx25B_annulus ⊆ W ∪ (Qv.Q.cornerChart k).chart.imgBall ∧
      Disjoint (F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      Disjoint (F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
        Z_body ∪
        (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
        (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
      Disjoint (F '' cdx25B_annulus) (s2bLocalFillGropeUnion S1 ∪
        ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) := by
  intro Frel U F
  obtain ⟨hFrel,ht,htT,hd,he,hRlo,hRhi,hΨA,hΨB,hSourceGerm,hArrivalEq,hAU,hDom,hAcd,hAbij,hAinj,hBandClear,hBandSphere,hArrivalSphere,hArrivalObs⟩ := hA
  have hU : IsOpen U := hcd.continuousOn.isOpen_inter_preimage hV hAU
  have hAnn : cdx25B_annulus ⊆ U := fun p hp => ⟨hsub hp,hDom (hImg ⟨p,hp,rfl⟩)⟩
  have hSplit : F '' cdx25B_annulus ⊆
      (Frel '' cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band) ∪ Frel '' cdx25B_turnArrival Sph := by
    rintro _ ⟨p,hp,rfl⟩
    rcases hImg ⟨p,hp,rfl⟩ with h | h
    · exact Or.inl ⟨Φ p,h,rfl⟩
    · exact Or.inr ⟨Φ p,h,rfl⟩
  have hBandW : Frel '' cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band ⊆ W := by
    intro x hx
    by_contra hn
    exact Set.disjoint_left.mp hBandClear hx (Or.inl (Or.inl (Or.inl (Or.inr hn))))
  have hArrBall : Frel '' cdx25B_turnArrival Sph ⊆ (Qv.Q.cornerChart k).chart.imgBall := by
    rintro _ ⟨_,⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩,rfl⟩
    change A.Frel (euc2ProdToEuc4 (u,v)) ∈ _
    rw [hFrel]
    change (S1.B.base k).F (S1.ρ k) (A.H.toEquiv (euc2ProdToEuc4 (u,v))) ∈ _
    rw [hArrivalEq u v hu]
    exact Sph.hArr_sub_cball ⟨_,⟨(u,v),⟨hu,hv⟩,rfl⟩,rfl⟩
  refine ⟨hU,hAnn,?_,?_,?_,?_,hSplit.trans (union_subset_union hBandW hArrBall),
    (hBandSphere.union_left hArrivalSphere).mono_left hSplit,?_,?_⟩
  · exact hAcd.comp (hcd.mono Set.inter_subset_left).contMDiffOn (fun _ hp => hp.2)
  · intro p hp
    let c := chartAt Euc4 (Frel (Φ p))
    have hD : DifferentiableAt ℝ (c ∘ Frel) (Φ p) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hAcd.contMDiffAt (hAU.mem_nhds hp.2)))).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((c ∘ Frel) ∘ Φ) p)
    rw [fderiv_comp _ hD ((hcd.contDiffAt (hV.mem_nhds hp.1)).differentiableAt (by simp))]
    exact (hAbij _ hp.2).comp (hbij _ hp.1)
  · intro a ha b hb he
    exact hinj ha hb (hAinj (hAnn ha).2 (hAnn hb).2 he)
  · intro q
    change Frel (Φ (handleToEuc4 q.1)) = _
    rw [hIn,Sph.hb_punc_eq]
    change A.Frel _ = _
    rw [hFrel]
    apply congrArg ((S1.B.base k).F (S1.ρ k))
    apply hArrivalEq
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg Sph.hρ_pos.le]
    exact mul_le_of_le_one_right Sph.hρ_pos.le (mem_closedBall_zero_iff.mp q.1.2.2)
  · refine (Disjoint.union_left (hBandClear.mono_right ?_) (hArrivalObs.mono_right ?_)).mono_left hSplit
    · intro p hp
      rcases hp with ((hK | hB) | hS) | hD
      · left; left; left; left; left; left; left; exact hK
      · left; left; left; left; left; left; right; exact hB
      · exact Or.inl (Or.inr hS)
      · obtain ⟨m,hm⟩ := mem_iUnion.mp hD
        rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)] at hm
        rcases hm with hn | ⟨u,_,hu⟩
        · by_cases he : m = k
          · exact Or.inr (he ▸ hn)
          · left; left; left; left; right
            exact mem_iUnion.mpr ⟨⟨m,he⟩,hn⟩
        · left; left; left; left; left; right
          exact mem_iUnion.mpr ⟨m,Or.inr ⟨u,hu⟩⟩
    · intro p hp
      rcases hp with ((hK | hB) | hS) | hD
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hK))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hB))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hS)))
      · exact Or.inr hD

  · refine (Disjoint.union_left (Disjoint.union_right ?_ ?_) (hArrivalObs.mono_right ?_)).mono_left hSplit
    · exact hBandClear.mono_right (fun _ h => Or.inl (Or.inl (Or.inr (Or.inl h))))
    · rw [Set.disjoint_left]
      intro x hx hc
      obtain ⟨l,hl⟩ := mem_iUnion.mp hc
      by_cases he : l = k
      · subst l
        rcases cdx25B_ownCollar_sub_half_union_retained (S1 := S1) k hl with hHalf | hRet
        · exact Set.disjoint_left.mp hBandClear hx (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hHalf)))))
        · have hStage : x ∈ (S1.T k).stage.toThickened.thickening := by
            rw [S1.stage1_thickening_eq]; exact Or.inl hRet
          exact Set.disjoint_left.mp hBandClear hx (Or.inl (Or.inr (mem_iUnion.mpr ⟨k,hStage⟩)))
      · exact Set.disjoint_left.mp hBandClear hx
          (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨l,he⟩,hl⟩))))))
    · rintro x (hLoc | hCol)
      · exact Or.inl (Or.inr hLoc)
      · exact Or.inl (Or.inl (Or.inr hCol))

end
#print axioms cdx25B_lift_carrier_turn_model
end Poincare4DModern.Core
