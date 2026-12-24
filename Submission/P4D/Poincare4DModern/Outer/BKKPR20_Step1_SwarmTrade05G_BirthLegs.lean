import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05G_BirthOuterIntegral

set_option maxSynthPendingDepth 3

noncomputable section


/-! Join the untouched approach/departure strip, the blended annulus,
and the inner attaching sphere into a single exact integral transit. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {M ι : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {F : M → ℝ} {hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F}
    {X : SmoothVectorField 5 M}
    {l c u : ℝ} {hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x}
    (S : W2SwarmStripProduct5D F hF X l c u hreg)
    (hnn : ∀ x, 0 ≤ X.lieDeriv F x)
    (hband : ∀ x, l < F x → F x < u → 0 < X.lieDeriv F x)
    {p₀ : ι → M} {W : ι → Set M} {η : ι → ℝ}
    (B : W2SwarmTransitBirthData5D F X p₀ W η)
    (hWpw : Pairwise (Disjoint on W)) (hWlf : LocallyFinite W)
    (hWstrip : ∀ i x, x ∈ W i → F x ∈ Set.Ioo l u)
    (O : ι → Set {x : M // F x = c}) (hOpw : Pairwise (Disjoint on O))
    (hO : ∀ i x, x ∈ W i → S.π_M4 x ∈ O i)

include hnn hband hWpw hWlf hWstrip hOpw hO in
theorem w2_swarm_birth_lower_leg_5d
    (i : ι) (θ r a : ℝ) (hr : 0 < r) (hrsmall : 4*r < B.r_m2 i)
    (ha : l < a) (hbelow : a < F (w2SwarmBirthOuterCircle B i false θ)) :
    W2SwarmTransit5D B.X_born
      {x | ¬ IsCriticalPt 5 B.F_born x ∧
        (x ∈ W i ∨ B.F_born x ∈ Set.Icc a (F (w2SwarmBirthOuterCircle B i false θ)))}
      (S.Ψ (S.π_M4 (w2SwarmBirthOuterCircle B i false θ),a))
      ((B.φ₂ i).symm (mkEuc5 (-r*Real.sin θ) (r*Real.cos θ) 0 0 0)) := by
  let h := Real.sqrt (B.R i^2-B.r_bot i^2)
  let z := mkEuc5 (-B.r_bot i*Real.sin θ) (B.r_bot i*Real.cos θ) (-h) 0 0
  let x := (B.e_box i).symm z
  let K := {y | ¬ IsCriticalPt 5 B.F_born y ∧ (y ∈ W i ∨ B.F_born y ∈ Set.Icc a (F x))}
  have hx : x = w2SwarmBirthOuterCircle B i false θ := rfl
  have hp := B.hparams i
  have hrt : 0 < B.r_bot i := hp.2.2.2.1
  have hlt : B.r_bot i < B.R i := by nlinarith [hp.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2,sq_nonneg (B.ρ i),hp.2.2.1]
  have harg : 0 < B.R i^2-B.r_bot i^2 := by nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < B.R i+B.r_bot i by linarith [hp.1])]
  have hh : 0 < h := Real.sqrt_pos.2 harg
  have hzsq : ‖z‖^2 = B.R i^2 := by
    rw [norm_sq_euc5]
    simp only [z,mkEuc5_zero,mkEuc5_one,mkEuc5_two,mkEuc5_three,mkEuc5_four]
    have hhsq : h^2 = B.R i^2-B.r_bot i^2 := Real.sq_sqrt harg.le
    nlinarith [congrArg (fun t : ℝ => B.r_bot i^2*t) (Real.sin_sq_add_cos_sq θ)]
  have hzn : ‖z‖ = B.R i := by nlinarith [norm_nonneg z,hp.1]
  have hzR : z ∈ Metric.closedBall 0 (B.R i) := by rw [Metric.mem_closedBall,dist_zero_right,hzn]
  have hxW : x ∈ W i := B.hW_R i ⟨z,hzR,rfl⟩
  have hxb := hWstrip i x hxW
  have hside : F x ≤ F (p₀ i)-|z 2| := by
    rw [B.hbox_F i z (B.hcb_R i hzR)]
    simp [z,abs_of_pos hh]
  have hstrip := w2_swarm_birth_untouched_strip_transit_5d S hnn hband B hWlf hWstrip O hOpw hO i z hzn
    ha hxb.2 (by simpa [hx] using hbelow) (Or.inl hside)
  have hstrip' : W2SwarmTransit5D B.X_born K (S.Ψ (S.π_M4 x,a)) x := by
    change W2SwarmTransit5D B.X_born _ (S.Ψ (S.π_M4 x,a)) (S.Ψ (S.π_M4 x,F x)) at hstrip
    rw [S.hUcol_inv x hxb.1 hxb.2] at hstrip
    exact w2_swarm_transit_mono_5d hstrip (fun y hy => ⟨hy.2,Or.inr hy.1⟩)
  have hout := w2_swarm_birth_outer_integral_5d hband B hWpw hWlf hWstrip i false θ
  have hin := w2_swarm_birth_inner_lower_transit_5d B i θ r hr hrsmall
  have hout' : W2SwarmTransit5D B.X_born {y | y ∈ W i ∧ ¬ IsCriticalPt 5 B.F_born y}
      x ((B.e_box i).symm (mkEuc5 (-B.r_bot i*Real.sin θ) (B.r_bot i*Real.cos θ) (-(B.ρ i^2+7*B.δ i)) 0 0)) := hout
  have he := w2_swarm_transit_trans_5d hout' hin
  exact w2_swarm_transit_trans_5d hstrip' (w2_swarm_transit_mono_5d he (fun y hy => ⟨hy.2,Or.inl hy.1⟩))

include hnn hband hWpw hWlf hWstrip hOpw hO in
theorem w2_swarm_birth_upper_leg_5d
    (i : ι) (θ r b : ℝ) (hr : 0 < r) (hrsmall : 4*r < B.r_m3 i)
    (hb : b < u) (habove : F (w2SwarmBirthOuterCircle B i true θ) < b) :
    W2SwarmTransit5D B.X_born
      {x | ¬ IsCriticalPt 5 B.F_born x ∧
        (x ∈ W i ∨ B.F_born x ∈ Set.Icc (F (w2SwarmBirthOuterCircle B i true θ)) b)}
      ((B.φ₃ i).symm (mkEuc5 0 0 0 (-r*Real.sin θ) (r*Real.cos θ)))
      (S.Ψ (S.π_M4 (w2SwarmBirthOuterCircle B i true θ),b)) := by
  let h := Real.sqrt (B.R i^2-B.r_top i^2)
  let z := mkEuc5 0 0 h (-B.r_top i*Real.sin θ) (B.r_top i*Real.cos θ)
  let x := (B.e_box i).symm z
  let K := {y | ¬ IsCriticalPt 5 B.F_born y ∧ (y ∈ W i ∨ B.F_born y ∈ Set.Icc (F x) b)}
  have hx : x = w2SwarmBirthOuterCircle B i true θ := rfl
  have hp := B.hparams i
  have hrt : 0 < B.r_top i := hp.2.2.2.2.2.1
  have hlt : B.r_top i < B.R i := by nlinarith [hp.2.2.2.2.2.2.1,hp.2.2.2.2.2.2.2.2.2,sq_nonneg (B.ρ i),hp.2.2.1]
  have harg : 0 < B.R i^2-B.r_top i^2 := by nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < B.R i+B.r_top i by linarith [hp.1])]
  have hh : 0 < h := Real.sqrt_pos.2 harg
  have hzsq : ‖z‖^2 = B.R i^2 := by
    rw [norm_sq_euc5]
    simp only [z,mkEuc5_zero,mkEuc5_one,mkEuc5_two,mkEuc5_three,mkEuc5_four]
    have hhsq : h^2 = B.R i^2-B.r_top i^2 := Real.sq_sqrt harg.le
    nlinarith [congrArg (fun t : ℝ => B.r_top i^2*t) (Real.sin_sq_add_cos_sq θ)]
  have hzn : ‖z‖ = B.R i := by nlinarith [norm_nonneg z,hp.1]
  have hzR : z ∈ Metric.closedBall 0 (B.R i) := by rw [Metric.mem_closedBall,dist_zero_right,hzn]
  have hxW : x ∈ W i := B.hW_R i ⟨z,hzR,rfl⟩
  have hxb := hWstrip i x hxW
  have hside : F (p₀ i)+|z 2| ≤ F x := by
    rw [B.hbox_F i z (B.hcb_R i hzR)]
    simp [z,abs_of_pos hh]
  have hstrip := w2_swarm_birth_untouched_strip_transit_5d S hnn hband B hWlf hWstrip O hOpw hO i z hzn
    hxb.1 hb (by simpa [hx] using habove) (Or.inr hside)
  have hstrip' : W2SwarmTransit5D B.X_born K x (S.Ψ (S.π_M4 x,b)) := by
    change W2SwarmTransit5D B.X_born _ (S.Ψ (S.π_M4 x,F x)) (S.Ψ (S.π_M4 x,b)) at hstrip
    rw [S.hUcol_inv x hxb.1 hxb.2] at hstrip
    exact w2_swarm_transit_mono_5d hstrip (fun y hy => ⟨hy.2,Or.inr hy.1⟩)
  have hout := w2_swarm_birth_outer_integral_5d hband B hWpw hWlf hWstrip i true θ
  have hin := w2_swarm_birth_inner_upper_transit_5d B i θ r hr hrsmall
  have hout' : W2SwarmTransit5D B.X_born {y | y ∈ W i ∧ ¬ IsCriticalPt 5 B.F_born y}
      ((B.e_box i).symm (mkEuc5 0 0 (B.ρ i^2+7*B.δ i) (-B.r_top i*Real.sin θ) (B.r_top i*Real.cos θ))) x := hout
  have he := w2_swarm_transit_trans_5d hin hout'
  exact w2_swarm_transit_trans_5d (w2_swarm_transit_mono_5d he (fun y hy => ⟨hy.2,Or.inl hy.1⟩)) hstrip'

#print axioms w2_swarm_birth_lower_leg_5d
#print axioms w2_swarm_birth_upper_leg_5d
end Poincare4DModern.Outer
