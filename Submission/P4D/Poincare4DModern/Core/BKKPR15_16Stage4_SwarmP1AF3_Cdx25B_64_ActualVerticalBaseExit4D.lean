import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_62_RawBaseExitGerm4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Carrier-only instantiation of the exact Euclidean exit-turn model.
The model proof is a separate lane; the local input below isolates its
precise output from the manifold geometry. Both turn pieces have
exact matching frames, cross-piece separation and native clearance. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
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

theorem cdx25B_carrier_vertical_exit_pieces_of_model
    {Z_body : Set M} {k : Qv.Q.S.κ}
    {Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k}
    {j : Fin (S1.C k).g} {z : BoundaryS1} {T : ℝ} {W : Set M}
    (hModel : ∀ (Ψ_adj : SmoothEucDiffeo 2) (y : ℝ) {d_exit R_base R_out δ_w ρ_max : ℝ},
      0 < d_exit → 0 < δ_w → 1 < R_out → R_out+2*δ_w < R_base → 0 < ρ_max →
      0 < LinearMap.det ((fderiv ℝ Ψ_adj.toEquiv (WithLp.toLp 2 ![(1/4:ℝ),y])).comp
        (tgReflY2D true)).toLinearMap →
      ∃ (p_turn : Euc 2) (δ_out : ℝ) (U : Set Euc4) (Ξ : Euc4 → Euc4),
        |p_turn 0+1/4| ≤ d_exit/2 ∧ p_turn 1 = y ∧
        0 < δ_out ∧ δ_out ≤ min δ_w ρ_max ∧
        IsOpen U ∧ cdx25B_annulus ⊆ U ∧ ContDiffOn ℝ ∞ Ξ U ∧
        (∀ p ∈ U, Function.Bijective (fderiv ℝ Ξ p)) ∧ InjOn Ξ cdx25B_annulus ∧
        (∀ q : attachingRegion, Ξ (handleToEuc4 q.1) =
          euc2ProdToEuc4 (Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1/4:ℝ),y+δ_w*q.1.2.1 1]),
            (R_base-δ_w*q.1.2.1 0) • q.1.1.1)) ∧
        (∀ q : attachingRegion, Ξ (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
          euc2ProdToEuc4 (Ψ_adj.toEquiv p_turn+δ_out • tgReflY2D true q.1.2.1,R_out • q.1.1.1)) ∧
        (∀ p ∈ cdx25B_annulus,
          -(1/4:ℝ)-d_exit ≤ (Ψ_adj.toEquiv.symm (euc4ToEuc2Prod (Ξ p)).1) 0 ∧
          (Ψ_adj.toEquiv.symm (euc4ToEuc2Prod (Ξ p)).1) 0 ≤ -(1/4:ℝ) ∧
          |(Ψ_adj.toEquiv.symm (euc4ToEuc2Prod (Ξ p)).1) 1-y| ≤ δ_w ∧
          R_out ≤ ‖(euc4ToEuc2Prod (Ξ p)).2‖ ∧ ‖(euc4ToEuc2Prod (Ξ p)).2‖ ≤ R_base+δ_w ∧
          (‖(euc4ToEuc2Prod p).1‖ < 3/2 → R_out < ‖(euc4ToEuc2Prod (Ξ p)).2‖)))
    (A : Cdx25BTurnReadyChart M) (hA : A.CarrierValid Z_body k Sph j z T W) :
    ∃ (a_exit : Euc 2) (δ_out R_out : ℝ) (C E : Cdx25B2RegularAnnulus M),
      0 < δ_out ∧ 1 < R_out ∧ R_out < A.R ∧
      (∀ q : attachingRegion, C.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
      (∀ q : attachingRegion,
        C.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) = E.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion,
        E.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
          (S1.B.base k).F (S1.ρ k)
            (euc2ProdToEuc4 (a_exit+δ_out • q.1.2.1,R_out • q.1.1.1))) ∧
      Disjoint (C.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus) ∧
      C.F '' cdx25B_annulus ⊆ W ∪ (Qv.Q.cornerChart k).chart.imgBall ∧
      E.F '' cdx25B_annulus ⊆ W ∧
      (W ∩ (Qv.Q.cornerChart k).chart.imgBall).Nonempty ∧
      Disjoint (C.F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      Disjoint (E.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) ∧
      Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus))
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_body ∪
        (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
        (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
      Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus))
        (s2bLocalFillGropeUnion S1 ∪ ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) := by
  obtain ⟨Ψ_adj,δ,Φ,C,hδ,hδ_le,ha,hdet,hCeq,hΦ,hCin,hCout,hNear,hFar,hCW,hMeet,hCSphere,hCObs,hCExt⟩ :=
    cdx25B_carrier_narrow_base_turn A hA
  obtain ⟨d_exit,ρ_max,R_out,hd_exit,hρmax,hRout,hRgap,hRlow,hRhi,hMargin,hRaw⟩ :=
    cdx25B_exit_model_actual_parameters A hA Ψ_adj hδ hδ_le ha Φ hCout
      (fun p hp hr => (hFar p hp hr).1)
  obtain ⟨p_turn,δ_out,V,Ξ,hpt,hpty,hδout,hδout_le,hV,hVsub,hVcd,hVbij,hVinj,hXin,hXout,hRange⟩ :=
    hModel Ψ_adj A.y hd_exit hδ hRout hRgap hρmax hdet
  have hBand : Ξ '' cdx25B_annulus ⊆ cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := hRange p hp
    refine ⟨euc4ToEuc2Prod (Ξ p),⟨?_,⟨hRlow.trans h₄,h₅.trans hRhi⟩⟩,
      euc2ProdToEuc4_euc4ToEuc2Prod _⟩
    simpa only [Equiv.apply_symm_apply] using
      hMargin (Ψ_adj.toEquiv.symm (euc4ToEuc2Prod (Ξ p)).1) h₁ h₂ h₃
  obtain ⟨E,hEeq,hEW,hEObs,hEExt,hESphere⟩ :=
    cdx25B_exit_model_carrier_lift A hA hV hVsub hVcd hVbij hVinj hBand
  have hA' := hA
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hDom,_,_,hAinj,_,_,_,_⟩ := hA'
  have hΞ : Ξ '' cdx25B_annulus ⊆ A.U := hBand.trans (subset_union_left.trans hDom)
  have hSep : Disjoint (C.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus) := by
    rw [hCeq,hEeq]
    exact cdx25B_turn_exit_separated A.Frel hAinj Ψ_adj A.R δ hΦ hΞ hNear
      (fun p hp hr => (hFar p hp hr).2) (fun p hp => (hRange p hp).2.2.2.2.1)
      (fun p hp => (hRange p hp).2.1) hδ
  have hRefl (v : Euc 2) : tgReflY2D true v = v := by ext i; fin_cases i <;> simp [tgReflY2D]
  refine ⟨Ψ_adj.toEquiv p_turn,δ_out,R_out,C,E,hδout,hRout,by linarith,hCin,?_,?_,hSep,
    hCW,hEW,hMeet,hCSphere,hESphere,hCObs.union_left hEObs,hCExt.union_left hEExt⟩
  · intro q
    rw [hCeq,hEeq,Function.comp_apply,Function.comp_apply,hCout q,hXin q]
  · intro q
    rw [hEeq,Function.comp_apply,hXout q,hRefl]
    exact hRaw p_turn hpt hpty δ_out hδout (hδout_le.trans (min_le_right _ _)) q

end
#print axioms cdx25B_carrier_vertical_exit_pieces_of_model
end Poincare4DModern.Core
