import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_61_ExitModelCarrierLift4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The exit turn can be located entirely in the identity germ of the
relative graph transport at its *outgoing face*. The native base frame
is therefore exact, not just a centerline or a frame in a transported
chart. Radius and width constraints are compatible at the same time. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

theorem cdx25B_raw_exit_germ_margin
    (Ψ_adj : SmoothEucDiffeo 2) (y : ℝ) {a : Euc 2} {g d : ℝ}
    (hg : 0 < g) (hd : 0 < d)
    (ha : Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1/4:ℝ),y]) = a) :
    ∃ (d_exit ρ_max : ℝ), 0 < d_exit ∧ d_exit ≤ d ∧ 0 < ρ_max ∧
      ∀ p : Euc 2, |p 0+1/4| ≤ d_exit/2 → p 1 = y →
        ∀ w : Euc 2, ‖w‖ ≤ 1 → ∀ δ : ℝ, 0 < δ → δ ≤ ρ_max →
          Ψ_adj.toEquiv p+δ • w ∈ Metric.ball a g := by
  let p₀ : Euc 2 := WithLp.toLp 2 ![-(1/4:ℝ),y]
  obtain ⟨e,he,hN⟩ := Metric.continuousAt_iff.mp
    Ψ_adj.contDiff_toFun.continuous.continuousAt (g/2) (half_pos hg)
  let d_exit := min e d
  refine ⟨d_exit,g/4,lt_min he hd,min_le_right _ _,by positivity,?_⟩
  intro p hp hp' w hw δ hδ hδle
  have hnorm : ‖p-p₀‖ = |p 0+1/4| := by
    have hs := EuclideanSpace.norm_sq_eq (p-p₀)
    rw [Fin.sum_univ_two] at hs
    have heq : ‖p-p₀‖^2 = (p 0+1/4)^2 := by
      simpa [p₀,PiLp.sub_apply,Real.norm_eq_abs,sq_abs,hp'] using hs
    nlinarith [norm_nonneg (p-p₀),abs_nonneg (p 0+1/4),sq_abs (p 0+1/4)]
  have hpdist : dist p p₀ < e := by
    rw [dist_eq_norm,hnorm]
    linarith [min_le_left e d]
  have hsmall := hN hpdist
  have ha₀ : Ψ_adj.toEquiv p₀ = a := ha
  rw [ha₀,dist_eq_norm] at hsmall
  rw [Metric.mem_ball,dist_eq_norm]
  have heq : Ψ_adj.toEquiv p+δ • w-a = (Ψ_adj.toEquiv p-a)+δ • w := by abel
  rw [heq]
  have ht := norm_add_le (Ψ_adj.toEquiv p-a) (δ • w)
  rw [norm_smul,Real.norm_of_nonneg hδ.le] at ht
  linarith [mul_le_of_le_one_right hδ.le hw]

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

theorem cdx25B_exit_model_actual_parameters
    {Z_body : Set M} {k : Qv.Q.S.κ}
    {Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k}
    {j : Fin (S1.C k).g} {z : BoundaryS1} {T : ℝ} {W : Set M}
    (A : Cdx25BTurnReadyChart M) (hA : A.CarrierValid Z_body k Sph j z T W)
    (Ψ_adj : SmoothEucDiffeo 2) {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ min (A.d/8) (A.e_band/8))
    (ha : Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1/4:ℝ),A.y]) =
      (S1.C k).u j+((S1.δ k).1 j+A.t) • z.1)
    (Φ : Euc4 → Euc4)
    (hOut : ∀ q : attachingRegion,
      Φ (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        euc2ProdToEuc4 (Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1/4:ℝ),A.y+δ*q.1.2.1 1]),
          (A.R-δ*q.1.2.1 0) • q.1.1.1))
    (hStrip : ∀ p ∈ cdx25B_annulus, 9/8 ≤ ‖(euc4ToEuc2Prod p).1‖ →
      (euc4ToEuc2Prod (Φ p)).1 ∈ A.Ψ.toEquiv ''
        {v : Euc 2 | |v 0| ≤ 1/4+A.d/2 ∧ |v 1-A.y| ≤ A.d/2}) :
    ∃ (d_exit ρ_max R_out : ℝ), 0 < d_exit ∧ 0 < ρ_max ∧
      1 < R_out ∧ R_out+2*δ < A.R ∧ A.R-A.e_band ≤ R_out ∧ A.R+δ ≤ A.R+A.e_band ∧
      (∀ p : Euc 2, -(1/4:ℝ)-d_exit ≤ p 0 → p 0 ≤ -(1/4:ℝ) →
        |p 1-A.y| ≤ δ → Ψ_adj.toEquiv p ∈ A.Ψ.toEquiv ''
          {v : Euc 2 | |v 0| ≤ 1/4+A.d ∧ |v 1-A.y| ≤ A.d}) ∧
      (∀ p : Euc 2, |p 0+1/4| ≤ d_exit/2 → p 1 = A.y →
        ∀ δ_out : ℝ, 0 < δ_out → δ_out ≤ ρ_max → ∀ q : attachingRegion,
          A.Frel (euc2ProdToEuc4 (Ψ_adj.toEquiv p+δ_out • q.1.2.1,R_out • q.1.1.1)) =
            (S1.B.base k).F (S1.ρ k)
              (euc2ProdToEuc4 (Ψ_adj.toEquiv p+δ_out • q.1.2.1,R_out • q.1.1.1))) := by
  obtain ⟨hFrel,_,_,hd,he,hRlo,_,_,_,⟨g,hg,hGerm⟩,_,_,_,_,_,_,_,_,_,_⟩ := hA
  obtain ⟨d₀,hd₀,hMargin⟩ := cdx25B_exitFace_margin A.Ψ Ψ_adj A.y A.R hd hδ Φ hOut hStrip
  obtain ⟨d_exit,ρ_max,hd_exit,hde_le,hρ_max,hRaw⟩ := cdx25B_raw_exit_germ_margin Ψ_adj A.y hg hd₀ ha
  have hδe : δ ≤ A.e_band/8 := hδ_le.trans (min_le_right _ _)
  refine ⟨d_exit,ρ_max,A.R-3*δ,hd_exit,hρ_max,by linarith,by linarith,by linarith,
    by linarith,fun p hp hp' hpy => hMargin p (by linarith) hp' hpy,?_⟩
  intro p hp hp' δ_out hδ_out hδ_out' q
  rw [hFrel]
  change (S1.B.base k).F (S1.ρ k) (A.H.toEquiv _) = _
  rw [hGerm _ _ (hRaw p hp hp' q.1.2.1 (mem_closedBall_zero_iff.mp q.1.2.2) δ_out hδ_out hδ_out')]

end
#print axioms cdx25B_raw_exit_germ_margin
#print axioms cdx25B_exit_model_actual_parameters
end Poincare4DModern.Core
