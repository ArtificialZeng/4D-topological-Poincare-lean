import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_71_NativeBaseChart4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01A_BaseTurnModel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Retain the lower normal-radius bound of the narrow model, and
its full certified product support. The extra radial gap is reserved
for the subsequent seam transition. -/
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


set_option maxHeartbeats 2500000 in
theorem cdx25B_carrier_narrow_base_turn_radial
    {Z_body : Set M} {k : Qv.Q.S.κ}
    {Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k}
    {j : Fin (S1.C k).g} {z : BoundaryS1} {T : ℝ} {W : Set M}
    (A : Cdx25BTurnReadyChart M) (hA : A.CarrierValid Z_body k Sph j z T W) :
    ∃ (Ψ_adj : SmoothEucDiffeo 2) (δ : ℝ) (Φ : Euc4 → Euc4)
      (C : Cdx25B2RegularAnnulus M),
      0 < δ ∧ δ ≤ min (A.d/8) (A.e_band/8) ∧
      Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1/4:ℝ),A.y]) =
        (S1.C k).u j+((S1.δ k).1 j+A.t) • z.1 ∧
      0 < LinearMap.det ((fderiv ℝ Ψ_adj.toEquiv (WithLp.toLp 2 ![(1/4:ℝ),A.y])).comp
        (tgReflY2D true)).toLinearMap ∧
      C.F = A.Frel ∘ Φ ∧
      Φ '' cdx25B_annulus ⊆ A.U ∧
      Φ '' cdx25B_annulus ⊆ cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band ∪
        cdx25B_turnArrival Sph ∧
      (∀ p ∈ cdx25B_annulus, A.R-A.e_band/2 ≤ ‖(euc4ToEuc2Prod (Φ p)).2‖) ∧
      (∀ q : attachingRegion, C.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
      (∀ q : attachingRegion,
        Φ (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
          euc2ProdToEuc4 (Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1/4:ℝ),A.y+δ*q.1.2.1 1]),
            (A.R-δ*q.1.2.1 0) • q.1.1.1)) ∧
      (∀ p ∈ cdx25B_annulus, ‖(euc4ToEuc2Prod p).1‖ ≤ 9/8 →
        A.R+2*δ < ‖(euc4ToEuc2Prod (Φ p)).2‖) ∧
      (∀ p ∈ cdx25B_annulus, 9/8 ≤ ‖(euc4ToEuc2Prod p).1‖ →
        (euc4ToEuc2Prod (Φ p)).1 ∈ A.Ψ.toEquiv ''
          {v : Euc 2 | |v 0| ≤ 1/4+A.d/2 ∧ |v 1-A.y| ≤ A.d/2} ∧
        (‖(euc4ToEuc2Prod p).1‖ < 3/2 →
          -(1/4:ℝ) < (Ψ_adj.toEquiv.symm (euc4ToEuc2Prod (Φ p)).1) 0)) ∧
      C.F '' cdx25B_annulus ⊆ W ∪ (Qv.Q.cornerChart k).chart.imgBall ∧
      (W ∩ (Qv.Q.cornerChart k).chart.imgBall).Nonempty ∧
      Disjoint (C.F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      Disjoint (C.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_body ∪
        (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
        (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
      Disjoint (C.F '' cdx25B_annulus) (s2bLocalFillGropeUnion S1 ∪
        ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) := by
  have hA' := hA
  obtain ⟨hFrel,ht,htT,hd,he,hRlo,hRhi,hΨA,hΨB,hSourceGerm,hArrivalEq,hAU,hDom,hAcd,hAbij,hAinj,
    hBandClear,hBandSphere,hArrivalSphere,hArrivalObs⟩ := hA'
  obtain ⟨Ψ_adj,δ,c_in,c_end,η_end,V,Φ,hδ,hδ_le,hcin,hcend,hη,hη',hΨadjA,hΨadjB,hdet,
    hV,hVsub,hVcd,hVbij,hVinj,hTailIn,hTailOut,hArr,hStrip⟩ :=
    childBAnn_model_framingBridge4D A.Ψ A.y (R_base := A.R) (R_top := 1+Sph.ε_punc) (half_pos hd) Sph.hρ_pos (half_pos he)
      (by linarith) (by linarith) true
  have hδ' : δ ≤ min (A.d/8) (A.e_band/8) := by
    apply le_min
    · linarith [hδ_le.trans (min_le_left _ _)]
    · linarith [hδ_le.trans (min_le_right _ _)]
  have hImageA (p : Euc4) (hp : p ∈ cdx25B_annulus)
      (h : ‖(euc4ToEuc2Prod p).1‖ ≤ 9/8) :
      Φ p ∈ cdx25B_turnArrival Sph := by
    obtain ⟨hu,hv,hv'⟩ := hArr p hp h
    refine ⟨euc4ToEuc2Prod (Φ p),⟨?_,⟨?_,hv'⟩⟩,euc2ProdToEuc4_euc4ToEuc2Prod _⟩
    · rw [hΨB] at hu; exact hu
    · linarith
  have hImageB (p : Euc4) (hp : p ∈ cdx25B_annulus)
      (h : 9/8 ≤ ‖(euc4ToEuc2Prod p).1‖) :
      Φ p ∈ cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band := by
    obtain ⟨hu,hv,hv',_⟩ := hStrip p hp h
    refine ⟨euc4ToEuc2Prod (Φ p),⟨?_,⟨by linarith,by linarith⟩⟩,
      euc2ProdToEuc4_euc4ToEuc2Prod _⟩
    obtain ⟨v,⟨hv₁,hv₂⟩,heq⟩ := hu
    exact ⟨v,⟨by linarith,by linarith⟩,heq⟩
  have hImg : Φ '' cdx25B_annulus ⊆ cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band ∪ cdx25B_turnArrival Sph := by
    rintro _ ⟨p,hp,rfl⟩
    rcases le_total ‖(euc4ToEuc2Prod p).1‖ (9/8:ℝ) with h|h
    · exact Or.inr (hImageA p hp h)
    · exact Or.inl (hImageB p hp h)
  have hRefl (v : Euc 2) : tgReflY2D true v = v := by ext i; fin_cases i <;> simp [tgReflY2D]
  have hIn (q : attachingRegion) :
      Φ (handleToEuc4 q.1) = euc2ProdToEuc4 (Sph.x_hit.1+Sph.ρ_punc • q.1.2.1,
        (1+Sph.ε_punc) • q.1.1.1) := by
    have hh := hTailIn 1 le_rfl (by norm_num) q
    rw [hΨB,hRefl] at hh
    simpa [handleToEuc4] using hh
  obtain ⟨hU,hUsub,hcd,hbij,hinj,hBdy,hImage,hSphere,hObs,hExt⟩ :=
    cdx25B_lift_carrier_turn_model A hA hV hVsub hVcd hVbij hVinj hImg hIn
  let C : Cdx25B2RegularAnnulus M := {
    U := V ∩ Φ ⁻¹' A.U
    F := A.Frel ∘ Φ
    hU := hU
    hSub := hUsub
    hcd := hcd
    hbij := hbij
    hinj := hinj }
  refine ⟨Ψ_adj,δ,Φ,C,hδ,hδ',hΨadjA.trans hΨA,hdet,rfl,hImg.trans hDom,hImg,?_,hBdy,?_,
    fun p hp hr => (hArr p hp hr).2.1,fun p hp hr => ⟨(hStrip p hp hr).1,(hStrip p hp hr).2.2.2⟩,
    hImage,?_,hSphere,hObs,hExt⟩
  · intro p hp
    rcases le_total ‖(euc4ToEuc2Prod p).1‖ (9/8:ℝ) with h|h
    · linarith [(hArr p hp h).2.1]
    · exact (hStrip p hp h).2.1
  · intro q
    exact hTailOut (3/2) (by linarith) le_rfl q |>.trans (by simp)
  · let q : attachingRegion := extra05E_baseAttPt
    let p := euc2ProdToEuc4 ((9/8:ℝ) • q.1.1.1,q.1.2.1)
    have hp : p ∈ cdx25B_annulus := cdx25B2_param_mem (by norm_num) (by norm_num) q
    have hr : ‖(euc4ToEuc2Prod p).1‖ = 9/8 := by
      dsimp [p]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 9/8),
        mem_sphere_zero_iff_norm.mp q.2,mul_one]
    have hb := hImageB p hp hr.ge
    have ha := hImageA p hp hr.le
    refine ⟨A.Frel (Φ p),?_,?_⟩
    · by_contra hn
      exact Set.disjoint_left.mp hBandClear ⟨_,hb,rfl⟩ (Or.inl (Or.inl (Or.inl (Or.inr hn))))
    · obtain ⟨⟨u,v⟩,⟨hu,hv⟩,heq⟩ := ha
      rw [← heq,hFrel]
      change (S1.B.base k).F (S1.ρ k) (A.H.toEquiv (euc2ProdToEuc4 (u,v))) ∈ _
      rw [hArrivalEq u v hu]
      exact Sph.hArr_sub_cball ⟨_,⟨(u,v),⟨hu,hv⟩,rfl⟩,rfl⟩

end
#print axioms cdx25B_carrier_narrow_base_turn_radial
end Poincare4DModern.Core
