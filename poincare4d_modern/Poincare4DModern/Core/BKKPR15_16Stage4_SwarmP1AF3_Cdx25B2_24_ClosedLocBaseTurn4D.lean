import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_43_LiftBaseTurnModel4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01A_BaseTurnModel4D

/-! On the original ClosedLoc route, rebuild the terminal segment of
the full external retained-base annulus in the certified band and
arrival cylinder. This lifts the explicit quarter-turn model with
the literal vertical puncture boundary and the full horizontal
normal frame at the shell-facing end. -/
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
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}


set_option maxHeartbeats 2000000 in
theorem cdx25B2_closedLoc_base_turn_exists
    {Body : Extra05ESub25BodyData G} {k : Qv.Q.S.κ}
    {Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (Body.branch y).bodyEnv) k}
    {j : Fin (S1.C k).g} {z : BoundaryS1} {T : ℝ} {W : Set M}
    (A : Cdx25BTurnReadyChart M) (hA : A.Valid Body k Sph j z T W) :
    ∃ (Ψ_adj : SmoothEucDiffeo 2) (δ_w c_end η_end : ℝ) (C : Cdx25B2RegularAnnulus M),
      0 < δ_w ∧ δ_w ≤ min (A.d/4) (A.e_band/4) ∧ 0 < c_end ∧
      0 < η_end ∧ η_end < 1/16 ∧
      Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1/4:ℝ),A.y]) =
        (S1.C k).u j+((S1.δ k).1 j+A.t) • z.1 ∧
      (∀ q : attachingRegion, C.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
      (∀ s : ℝ, 3/2-η_end ≤ s → s ≤ 3/2 → ∀ q : attachingRegion,
        C.F (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1)) =
          A.Frel (euc2ProdToEuc4 (Ψ_adj.toEquiv (WithLp.toLp 2
            ![-(1/4:ℝ)-c_end*(s-3/2),A.y+δ_w*q.1.2.1 1]),
            (A.R-δ_w*q.1.2.1 0) • q.1.1.1))) ∧
      C.F '' cdx25B_annulus ⊆ W ∪ (Qv.Q.cornerChart k).chart.imgBall ∧
      (W ∩ (Qv.Q.cornerChart k).chart.imgBall).Nonempty ∧
      Disjoint (C.F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      Disjoint (C.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪ (⋃ y, (Body.branch y).bodyEnv) ∪
        (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
        (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) := by
  have hA' := hA
  obtain ⟨hFrel,ht,htT,hd,he,hRlo,hRhi,hΨA,hΨB,hSourceGerm,hArrivalEq,hAU,hDom,hAcd,hAbij,hAinj,
    hBandClear,hBandSphere,hArrivalSphere,hArrivalObs⟩ := hA'
  obtain ⟨Ψ_adj,δ,c_in,c_end,η_end,V,Φ,hδ,hδ_le,hcin,hcend,hη,hη',hΨadjA,hΨadjB,hdet,
    hV,hVsub,hVcd,hVbij,hVinj,hTailIn,hTailOut,hArr,hStrip⟩ :=
    childBAnn_model_framingBridge4D A.Ψ A.y hd Sph.hρ_pos he hRlo hRhi true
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
    exact ⟨euc4ToEuc2Prod (Φ p),⟨hu,⟨hv,hv'⟩⟩,euc2ProdToEuc4_euc4ToEuc2Prod _⟩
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
  obtain ⟨hU,hUsub,hcd,hbij,hinj,hBdy,hImage,hSphere,hObs⟩ :=
    cdx25B_lift_base_turn_model A hA hV hVsub hVcd hVbij hVinj hImg hIn
  let C : Cdx25B2RegularAnnulus M := {
    U := V ∩ Φ ⁻¹' A.U
    F := A.Frel ∘ Φ
    hU := hU
    hSub := hUsub
    hcd := hcd
    hbij := hbij
    hinj := hinj }
  refine ⟨Ψ_adj,δ,c_end,η_end,C,hδ,hδ_le,hcend,hη,hη',hΨadjA.trans hΨA,hBdy,?_,hImage,?_,
    hSphere,hObs⟩
  · intro s hs hs' q
    change A.Frel (Φ _) = _
    rw [hTailOut s hs hs' q]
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


/-- The exact already-certified base segment from module 36 is connected
to its own V2 puncture after a permitted constant normal thinning. -/
theorem cdx25B2_closedLoc_segment_turn
    (Body : Extra05ESub25BodyData G) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
      (⋃ y, (Body.branch y).bodyEnv) k)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (own : S2BOwnBaseProbe Qv hLift)
    (hOwn : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) own.Z_own_probe)
    (hRetNS : ∀ m : Qv.Q.S.κ, m ≠ k →
      Disjoint (S1.B.swarmRetainedBase S1.ρ k) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (j : Fin (S1.C k).g) (z : BoundaryS1) {T : ℝ} (hT : 0 < T)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    {W : Set M} (hW : IsOpen W) (hRoom : S1.B.swarmRetainedBase S1.ρ k ⊆ W)
    (hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) W) :
    ∃ Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
        (⋃ y, (Body.branch y).bodyEnv) k,
      Sph'.D_sph.disc.core = Sph.D_sph.disc.core ∧
      discCoreMap4D Sph'.D_sph.disc = discCoreMap4D Sph.D_sph.disc ∧
      ∃ (A : Cdx25BTurnReadyChart M) (Ψ_adj : SmoothEucDiffeo 2)
        (δ_w c_end η_end : ℝ) (C : Cdx25B2RegularAnnulus M),
        A.Valid Body k Sph' j z T W ∧
        0 < δ_w ∧ δ_w ≤ min (A.d/4) (A.e_band/4) ∧ 0 < c_end ∧
        0 < η_end ∧ η_end < 1/16 ∧
        Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1/4:ℝ),A.y]) =
          (S1.C k).u j+((S1.δ k).1 j+A.t) • z.1 ∧
        (∀ q : attachingRegion, C.F (handleToEuc4 q.1) = Sph'.b_punc.map q) ∧
        (∀ s : ℝ, 3/2-η_end ≤ s → s ≤ 3/2 → ∀ q : attachingRegion,
          C.F (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1)) =
            A.Frel (euc2ProdToEuc4 (Ψ_adj.toEquiv (WithLp.toLp 2
              ![-(1/4:ℝ)-c_end*(s-3/2),A.y+δ_w*q.1.2.1 1]),
              (A.R-δ_w*q.1.2.1 0) • q.1.1.1))) ∧
        C.F '' cdx25B_annulus ⊆ W ∪ (Qv.Q.cornerChart k).chart.imgBall ∧
        (W ∩ (Qv.Q.cornerChart k).chart.imgBall).Nonempty ∧
        Disjoint (C.F '' cdx25B_annulus)
          (Sph'.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
        Disjoint (C.F '' cdx25B_annulus)
          (stage3WhitneyObstacle P Qv.Q.S.F' ∪ (⋃ y, (Body.branch y).bodyEnv) ∪
          (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
          (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) := by
  have hSeg : Cdx25BConcreteBaseSegment Body k Sph j z T W :=
    cdx25B_exactCore_clear_base_annulus_closedLoc Body k Sph hFull own hOwn hRetNS j z hT
      hCL hW hRoom hSmall
  obtain ⟨Sph',hc,hm,A,hA⟩ := cdx25B_turn_ready_chart Body k Sph j z T W hSeg
  obtain ⟨Ψ',δ,c,e,C,h⟩ := cdx25B2_closedLoc_base_turn_exists A hA
  exact ⟨Sph',hc,hm,A,Ψ',δ,c,e,C,hA,h⟩

end
#print axioms cdx25B2_closedLoc_base_turn_exists
#print axioms cdx25B2_closedLoc_segment_turn
end Poincare4DModern.Core
