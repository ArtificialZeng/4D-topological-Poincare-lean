import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_72_RadiallySeparatedBaseTurn4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Reserve a strict radial gap and arbitrary positional margin at the
native exit. The earlier choice R-3δ is insufficient for the model's
exported lower bound R-e/2. Use R-3e/4 instead. -/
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

theorem cdx25B_exit_model_radial_parameters
    {Z_body : Set M} {k : Qv.Q.S.κ}
    {Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k}
    {j : Fin (S1.C k).g} {z : BoundaryS1} {T : ℝ} {W : Set M}
    (A : Cdx25BTurnReadyChart M) (hA : A.CarrierValid Z_body k Sph j z T W)
    (Ψ_adj : SmoothEucDiffeo 2) {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ min (A.d/8) (A.e_band/8))
    (ha : Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1/4:ℝ),A.y]) =
      (S1.C k).u j+((S1.δ k).1 j+A.t) • z.1)
    {g_pos : ℝ} (hg_pos : 0 < g_pos)
    (Φ : Euc4 → Euc4)
    (hOut : ∀ q : attachingRegion,
      Φ (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        euc2ProdToEuc4 (Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1/4:ℝ),A.y+δ*q.1.2.1 1]),
          (A.R-δ*q.1.2.1 0) • q.1.1.1))
    (hStrip : ∀ p ∈ cdx25B_annulus, 9/8 ≤ ‖(euc4ToEuc2Prod p).1‖ →
      (euc4ToEuc2Prod (Φ p)).1 ∈ A.Ψ.toEquiv ''
        {v : Euc 2 | |v 0| ≤ 1/4+A.d/2 ∧ |v 1-A.y| ≤ A.d/2}) :
    ∃ (d_exit ρ_max R_out : ℝ), 0 < d_exit ∧ 0 < ρ_max ∧
      1 < R_out ∧ R_out+2*δ < A.R ∧ R_out < A.R-A.e_band/2 ∧ A.R-A.e_band ≤ R_out ∧ A.R+δ ≤ A.R+A.e_band ∧
      (∀ p : Euc 2, -(1/4:ℝ)-d_exit ≤ p 0 → p 0 ≤ -(1/4:ℝ) →
        |p 1-A.y| ≤ δ → Ψ_adj.toEquiv p ∈ A.Ψ.toEquiv ''
          {v : Euc 2 | |v 0| ≤ 1/4+A.d ∧ |v 1-A.y| ≤ A.d}) ∧
      (∀ p : Euc 2, |p 0+1/4| ≤ d_exit/2 → p 1 = A.y →
        dist (Ψ_adj.toEquiv p) ((S1.C k).u j+((S1.δ k).1 j+A.t) • z.1) < g_pos) ∧
      (∀ p : Euc 2, |p 0+1/4| ≤ d_exit/2 → p 1 = A.y →
        ∀ δ_out : ℝ, 0 < δ_out → δ_out ≤ ρ_max → ∀ q : attachingRegion,
          A.Frel (euc2ProdToEuc4 (Ψ_adj.toEquiv p+δ_out • q.1.2.1,R_out • q.1.1.1)) =
            (S1.B.base k).F (S1.ρ k)
              (euc2ProdToEuc4 (Ψ_adj.toEquiv p+δ_out • q.1.2.1,R_out • q.1.1.1))) := by
  obtain ⟨hFrel,_,_,hd,he,hRlo,_,_,_,⟨g,hg,hGerm⟩,_,_,_,_,_,_,_,_,_,_⟩ := hA
  obtain ⟨d₀,hd₀,hMargin⟩ := cdx25B_exitFace_margin A.Ψ Ψ_adj A.y A.R hd hδ Φ hOut hStrip
  obtain ⟨d_exit,ρ_max,hd_exit,hde_le,hρ_max,hRaw⟩ := cdx25B_raw_exit_germ_margin Ψ_adj A.y (lt_min hg hg_pos) hd₀ ha
  have hδe : δ ≤ A.e_band/8 := hδ_le.trans (min_le_right _ _)
  refine ⟨d_exit,ρ_max,A.R-3*A.e_band/4,hd_exit,hρ_max,by linarith,by linarith,by linarith,by linarith,
    by linarith,fun p hp hp' hpy => hMargin p (by linarith) hp' hpy,?_,?_⟩
  · intro p hp hp'
    have hh := hRaw p hp hp' 0 (by simp) ρ_max hρ_max le_rfl
    simp only [smul_zero,add_zero,Metric.mem_ball] at hh
    exact hh.trans_le (min_le_right _ _)
  · intro p hp hp' δ_out hδ_out hδ_out' q
    rw [hFrel]
    change (S1.B.base k).F (S1.ρ k) (A.H.toEquiv _) = _
    rw [hGerm _ _ (Metric.ball_subset_ball (min_le_left _ _) (hRaw p hp hp' q.1.2.1
      (mem_closedBall_zero_iff.mp q.1.2.2) δ_out hδ_out hδ_out'))]

end
#print axioms cdx25B_exit_model_radial_parameters
end Poincare4DModern.Core
