import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_73_RadialExitParameters4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Retain native-coordinate supports for both actual turn pieces.
The entire open composite must sit above the next seam bridge's
maximum radius. The native exit can be chosen arbitrarily close to
the prescribed source anchor. -/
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

def cdx25B_nativeRetProduct (k : Qv.Q.S.κ) (R : ℝ) : Set Euc4 :=
  euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g,
    (S1.δ k).1 j ≤ ‖u-(S1.C k).u j‖} ×ˢ Metric.closedBall (0 : Euc 2) R)

theorem cdx25B_carrier_radial_exit_pieces_of_model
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
    (A : Cdx25BTurnReadyChart M) (hA : A.CarrierValid Z_body k Sph j z T W)
    (hHsnd : ∀ p : Euc4, euc4SndCLM (A.H.toEquiv p) = euc4SndCLM p)
    (hHfix : ∀ u v : Euc 2, u ∉ cdx25B_strictBase S1 k →
      A.H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v))
    (hNative : cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band ∪ cdx25B_turnArrival Sph ⊆
      euc2ProdToEuc4 '' (cdx25B_strictBase S1 k ×ˢ Metric.closedBall (0 : Euc 2) (1+Sph.ε_punc)))
    {g_pos : ℝ} (hg_pos : 0 < g_pos) :
    ∃ (a_exit : Euc 2) (δ_out R_out : ℝ) (C E : Cdx25B2RegularAnnulus M),
      0 < δ_out ∧ 1 < R_out ∧ R_out < A.R ∧
      dist a_exit ((S1.C k).u j+((S1.δ k).1 j+A.t) • z.1) < g_pos ∧
      C.F '' cdx25B_annulus ⊆ (S1.B.base k).F (S1.ρ k) ''
        (cdx25B_nativeRetProduct (S1 := S1) k (1+Sph.ε_punc) ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}) ∧
      E.F '' cdx25B_openAnnulus ⊆ (S1.B.base k).F (S1.ρ k) ''
        (cdx25B_nativeRetProduct (S1 := S1) k (1+Sph.ε_punc) ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}) ∧
      E.F '' cdx25B_annulus ⊆ (S1.B.base k).F (S1.ρ k) ''
        (cdx25B_nativeRetProduct (S1 := S1) k (1+Sph.ε_punc) ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖}) ∧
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
  obtain ⟨Ψ_adj,δ,Φ,C,hδ,hδ_le,ha,hdet,hCeq,hΦ,hΦSup,hRad,hCin,hCout,hNear,hFar,hCW,hMeet,hCSphere,hCObs,hCExt⟩ :=
    cdx25B_carrier_narrow_base_turn_radial A hA
  obtain ⟨d_exit,ρ_max,R_out,hd_exit,hρmax,hRout,hRgap,hRsep,hRlow,hRhi,hMargin,hPos,hRaw⟩ :=
    cdx25B_exit_model_radial_parameters A hA Ψ_adj hδ hδ_le ha hg_pos Φ hCout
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
  have hFrel := hA.1
  have hPres (p : Euc4) (hp : p ∈ cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band ∪ cdx25B_turnArrival Sph) :
      A.H.toEquiv p ∈ cdx25B_nativeRetProduct (S1 := S1) k (1+Sph.ε_punc) := by
    obtain ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ := hNative hp
    have h := cdx25B_fixed_compl_preserves A.H (cdx25B_strictBase S1 k) hHsnd hHfix u v hu
    exact ⟨(euc4FstCLM (A.H.toEquiv (euc2ProdToEuc4 (u,v))),v),
      ⟨⟨h.1.le,fun j => (h.2 j).le⟩,hv⟩,(cdx25B_normal_preserving_apply A.H hHsnd u v).symm⟩
  have hNorm (p : Euc4) : ‖(euc4ToEuc2Prod (A.H.toEquiv p)).2‖ =
      ‖(euc4ToEuc2Prod p).2‖ := congrArg norm (hHsnd p)
  refine ⟨Ψ_adj.toEquiv p_turn,δ_out,R_out,C,E,hδout,hRout,by linarith,hPos p_turn hpt hpty,?_,?_,?_,hCin,?_,?_,hSep,
    hCW,hEW,hMeet,hCSphere,hESphere,hCObs.union_left hEObs,hCExt.union_left hEExt⟩
  · rintro _ ⟨p,hp,rfl⟩
    rw [hCeq,Function.comp_apply,hFrel,Function.comp_apply]
    exact ⟨A.H.toEquiv (Φ p),⟨hPres _ (hΦSup ⟨p,hp,rfl⟩),by change R_out < ‖(euc4ToEuc2Prod (A.H.toEquiv (Φ p))).2‖; rw [hNorm]; exact hRsep.trans_le (hRad p hp)⟩,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    have hp' : p ∈ cdx25B_annulus := ⟨hp.1,hp.2.1.le,hp.2.2⟩
    rw [hEeq,Function.comp_apply,hFrel,Function.comp_apply]
    exact ⟨A.H.toEquiv (Ξ p),⟨hPres _ (Or.inl (hBand ⟨p,hp',rfl⟩)),by
      change R_out < ‖(euc4ToEuc2Prod (A.H.toEquiv (Ξ p))).2‖
      rw [hNorm]; exact (hRange p hp').2.2.2.2.2 hp.2.1⟩,rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    rw [hEeq,Function.comp_apply,hFrel,Function.comp_apply]
    exact ⟨A.H.toEquiv (Ξ p),⟨hPres _ (Or.inl (hBand ⟨p,hp,rfl⟩)),by
      change R_out ≤ ‖(euc4ToEuc2Prod (A.H.toEquiv (Ξ p))).2‖
      rw [hNorm]; exact (hRange p hp).2.2.2.1⟩,rfl⟩
  · intro q
    rw [hCeq,hEeq,Function.comp_apply,Function.comp_apply,hCout q,hXin q]
  · intro q
    rw [hEeq,Function.comp_apply,hXout q,hRefl]
    exact hRaw p_turn hpt hpty δ_out hδout (hδout_le.trans (min_le_right _ _)) q

end
#print axioms cdx25B_carrier_radial_exit_pieces_of_model
end Poincare4DModern.Core
